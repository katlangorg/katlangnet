import Proofs.M4.BundleFlow

/-! Grouping and block delimiters immediately spend a fresh output
slot. Brackets allocate an item list without creating a scope. -/

namespace RustM4.ParserRoom.Bundles.Pass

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
  repeat' bundle_step

theorem placeholder (p : Parser) (span) :
    Balanced p.tree p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  apply yield_node

theorem reference (p : Parser) (token grace span attached) :
    Balanced p.tree p.stack (grammar.Parser.reference p token grace span attached) := by
  unfold grammar.Parser.reference
  repeat' bundle_step

theorem after_token (p : Parser) (token) :
    Balanced p.tree p.stack (expression.Parser.after_token p token) := by
  unfold expression.Parser.after_token
  apply placeholder

theorem delimited (p : Parser) (what) :
    Balanced p.tree p.stack (expression.Parser.delimited p what) := by
  intro q run
  rw [expression.Parser.delimited] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨beginning,_⟩,_,run⟩ := returned run
  cases beginning
  · cases Result.ok_injective run; exact Step.refl _ _
  obtain ⟨block,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨u,wait,run⟩ := returned run
  have prefix' := allocate alloc ((body make).flow p.stack)
  have mid : Funded p.tree p.stack u.tree u.stack := prefix'.trans (expr _ _ _ wait)
  cases block
  · exact mid.trans (begin_group u _ _ run)
  exact mid.trans (begin_block u _ _ run)

theorem brackets (p : Parser) (lhs) :
    Balanced p.tree p.stack (expression.Parser.brackets p lhs) := by
  unfold expression.Parser.brackets
  repeat' bundle_step

theorem prefix_not (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' bundle_step

theorem junk (p : Parser) (t issue) :
    Balanced p.tree p.stack (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' first | apply placeholder | bundle_step

theorem unexpected (p : Parser) (t) :
    Balanced p.tree p.stack (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' first | apply placeholder | bundle_step

theorem initial_star (p : Parser) (t) :
    Balanced p.tree p.stack (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' first | apply placeholder | bundle_step

theorem identifier (p : Parser) :
    Balanced p.tree p.stack (grammar.Parser.name p) := by
  unfold grammar.Parser.name
  repeat' first | apply tildes | apply reference | apply placeholder | bundle_step

end RustM4.ParserRoom.Bundles.Pass
