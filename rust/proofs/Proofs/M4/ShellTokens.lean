import Proofs.M4.ShellFlow

/-! The two scope-producing callbacks carry the same fresh address. -/

namespace RustM4.ParserRoom.Shells.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

private abbrev Tildes (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × Stack × Option raw.Node × grammar.Run) =>
    Moves p.tree p.stack out.2.1 out.2.2.2.2.1)

private theorem tildes_loop : ∀ p x, Tildes p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact Moves.refl _ _
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact Moves.refl _ _
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run

theorem tildes (p : Parser) (first) :
    Stays p.tree p.stack (grammar.Parser.tildes p first) := by
  intro result run
  rw [grammar.Parser.tildes] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact tildes_loop _ _ _ loop

theorem yield_node (p : Parser) (form span chain) (safe : Form p.tree form) :
    Stays p.tree p.stack (expression.Parser.yield_node p form span chain) := by
  intro q get
  rw [expression.Parser.yield_node] at get
  obtain ⟨⟨_,_⟩,call,get⟩ := returned get
  cases Result.ok_injective get
  exact (emit call (fun _ => safe)).moves _

theorem plain {f : raw.Form} (p : Parser) (span chain)
    (absent : ∀ i, f = .Block i → False) :
    Stays p.tree p.stack (expression.Parser.yield_node p f span chain) :=
  yield_node _ _ _ _ fun i h => (absent i h).elim

theorem placeholder (p : Parser) (span) :
    Stays p.tree p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  apply plain;intro _ h;cases h

theorem reference (p : Parser) (token grace span attached) :
    Stays p.tree p.stack (grammar.Parser.reference p token grace span attached) := by
  unfold grammar.Parser.reference
  repeat' shell_step

theorem after_token (p : Parser) (token) :
    Stays p.tree p.stack (expression.Parser.after_token p token) := by
  unfold expression.Parser.after_token
  apply placeholder

theorem delimited (p : Parser) (what) :
    Stays p.tree p.stack (expression.Parser.delimited p what) := by
  intro q run start
  rw [expression.Parser.delimited] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨b,r⟩,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run;exact Moves.refl _ _ start
  obtain ⟨block,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨⟨i,t⟩,alloc,run⟩ := returned run
  obtain ⟨u,save,run⟩ := returned run
  have fresh := allocate alloc
  have free := fresh.free ((bundle make).valid start.tree)
  have push : Moves t p.stack u.tree u.stack :=
    expr {p with input := r,tree := t} (.Body what i p.input.at) free u save
  have next := ((bundle make).trans fresh.step).moves p.stack
  have ready := next.trans push
  have bound : Free u.tree i.val := push.old (next start).1 free
  cases block
  · exact ready.trans (begin_group u i bound q run) start
  exact ready.trans (begin_block u i bound q run) start

theorem brackets (p : Parser) (lhs) :
    Stays p.tree p.stack (expression.Parser.brackets p lhs) := by
  unfold expression.Parser.brackets
  repeat' shell_step

theorem prefix_not (p : Parser) :
    Stays p.tree p.stack (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' shell_step

theorem junk (p : Parser) (t issue) :
    Stays p.tree p.stack (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' first | apply placeholder | shell_step

theorem unexpected (p : Parser) (t) :
    Stays p.tree p.stack (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' first | apply placeholder | shell_step

theorem initial_star (p : Parser) (t) :
    Stays p.tree p.stack (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' first | apply placeholder | shell_step

theorem identifier (p : Parser) :
    Stays p.tree p.stack (grammar.Parser.name p) := by
  unfold grammar.Parser.name
  repeat' first | apply tildes | apply reference | apply placeholder | shell_step

end RustM4.ParserRoom.Shells.Pass
