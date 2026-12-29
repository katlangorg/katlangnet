import Proofs.M4.FamilyFind
import Proofs.M4.FamilyMutation

/-! Inspect the actual spelling read by the completed clause. Even a
duplicate or recovered clause records its own list of parameters. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open declarations

variable {p q : Parser} {t : Units}

abbrev At (t : Units) (p : Parser) := State t p.tree p.declarations.tables.val p.stack
abbrev Due (t : Units) (p : Parser) (x : Action) :=
  Before t p.tree p.declarations.tables.val p.stack x

theorem output_body {rows i}
    (call : declarations.Parser.output_body p rows = .ok (i,q)) :
    Keeps p.tree q.tree ∧ q.stack = p.stack ∧ q.declarations = p.declarations := by
  rw [declarations.Parser.output_body] at call
  obtain ⟨single,_,call⟩ := returned call
  cases single
  case' some =>
    obtain ⟨e,_,call⟩ := returned call
    cases k : e.form <;> rw [k] at call
    case Block =>
      cases Result.ok_injective call
      exact ⟨Keeps.refl _,rfl,rfl⟩
  all_goals
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨allocate make,rfl,rfl⟩

theorem property {scope spelling pub marker rows}
    (ok : Due t p (.Body (.Property scope spelling pub marker rows)))
    (run : declarations.Parser.property p t scope spelling pub marker rows = .ok q) :
    At t q := by
  obtain ⟨xs,prior,h⟩ := ok
  have word : Words.Within t spelling := h.tasks.1
  have tail := h.skip rfl
  rw [declarations.Parser.property.eq_def] at run
  obtain ⟨⟨i,u⟩,make,run⟩ := returned run
  obtain ⟨mid,stack,tables⟩ := output_body make
  obtain ⟨⟨v,_⟩,adjust,run⟩ := returned run
  have same : v.tree = u.tree ∧ v.stack = p.stack ∧ v.declarations = p.declarations := by
    cases marker
    · cases Result.ok_injective adjust;exact ⟨rfl,stack,tables⟩
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨⟨_,_⟩,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust;exact ⟨rfl,stack,tables⟩
  obtain ⟨_,put,run⟩ := returned run
  cases Result.ok_injective run
  rw [same.1] at put
  simp only [At,same.2.1,same.2.2]
  exact ⟨_,prior,tail.slots,tail.tasks,(mid tail.written).add put word rfl⟩

theorem family_mut {d id f back}
    (call : groups.Declarations.family_mut d id = .ok (f,back)) :
    ∀ z, (back z).tables = d.tables := by
  rw [groups.Declarations.family_mut] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  cases Result.ok_injective call
  exact fun _ => rfl

theorem finish_clause {w : Driver.SourceFile} {pending}
    (ok : Due w.text p (.Body (.Clause pending))) (tape : SameTape w p.input)
    (run : groups.Parser.finish_clause p pending = .ok q) : At w.text q := by
  obtain ⟨_,prior,h⟩ := ok
  have tail := h.skip rfl
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,token,run⟩ := returned run
  obtain ⟨⟨_,u⟩,create,run⟩ := returned run
  obtain ⟨mid,stack,tables⟩ := output_body create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,edit,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  have saved := (mid tail.written).append h.tasks.1.2 edit push
    (tape.at_index token).source h.tasks.1.1 marker
  obtain ⟨⟨_,_⟩,fam,run⟩ := returned run
  have keep := family_mut fam
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    split at run
    case' isFalse => obtain ⟨_,_,run⟩ := returned run
    case' isTrue =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      case' isFalse =>
        split at run
        all_goals first | split at run | (obtain ⟨_,_,run⟩ := returned run; obtain ⟨_,_,run⟩ := returned run)
  all_goals
    cases Result.ok_injective run
    simp only [At,keep,tables,stack]
    exact ⟨_,prior,tail.slots,tail.tasks,saved⟩

end RustM4.ParserRoom.Registry
