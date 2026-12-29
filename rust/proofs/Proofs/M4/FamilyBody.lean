import Proofs.M4.FamilyFinish
import Proofs.M4.FamilyName
import Proofs.M4.FamilyOpenList
import Proofs.M4.FamilyOrder
import Proofs.M4.FamilyPublish

/-! A row closes its table or reinstates its scope before any new
header. In particular a declaration recovered after a Grace marker
still uses the spelling from the source tape. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

variable {p q : Parser} {w : Driver.SourceFile}

theorem reserved (p : Parser) (stop) :
    Stays p.tree p.declarations.tables.val p.stack (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' family_step

private theorem rescope {t a ts s} {scope other : ScopeState}
    (due : Before t a ts s (.Body (.Scope scope))) (same : other.table = scope.table) :
    Before t a ts s (.Body (.Scope other)) := by
  obtain ⟨_,m,h⟩ := due
  refine ⟨_,m,h.slots,⟨?_,h.tasks.2⟩,?_⟩
  · simp only [Next,same]
    exact h.tasks.1
  simp only [active,levels,List.flatMap_cons,key,same]
  exact h.written

set_option maxHeartbeats 960000 in
theorem row {scope : ScopeState} (ok : Due w.text p (.Body (.Scope scope)))
    (saved : SameTape w p.input) (run : declarations.Parser.row p w.text scope = .ok q) :
    At w.text q := by
  rw [declarations.Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨eof,_,run⟩ := returned run
  cases eof
  case true => exact complete_groups ok run
  obtain ⟨closer,_,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨_,root⟩,_,run⟩ := returned run
    cases root
    · exact complete_groups (p := p) (rescope ok (by rfl)) run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    rw [Parser.body] at run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact Before.restore (rescope ok (by rfl)) push
  obtain ⟨r,adjust,run⟩ := returned run
  have tape : SameTape w r := by
    split at adjust
    case isFalse => cases Result.ok_injective adjust;exact saved
    obtain ⟨same,_,adjust⟩ := returned adjust
    cases same
    · cases Result.ok_injective adjust;exact saved
    obtain ⟨starts,_,adjust⟩ := returned adjust
    cases starts
    case true => exact saved.unseparated adjust
    obtain ⟨decl,_,adjust⟩ := returned adjust
    cases decl
    · cases Result.ok_injective adjust;exact saved
    exact saved.unseparated adjust
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have mid : Due w.text ⟨u,t,v,c,s,o⟩ (.Body (.Scope scope)) ∧ SameTape w u := by
    cases grace
    · cases Result.ok_injective move;exact ⟨ok,tape⟩
    obtain ⟨⟨_,_⟩,take,move⟩ := returned move
    obtain ⟨⟨_,_⟩,suf,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    obtain ⟨_,err,move⟩ := returned move
    cases Result.ok_injective move
    rw [patterns.Parser.consume_postfix] at suf
    obtain ⟨_,walk,suf⟩ := returned suf
    cases Result.ok_injective suf
    have old := SameTape.suffix_loop _ _ _ walk (tape.advance take).2
    exact ⟨ok,old.error err⟩
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true => exact begin_open (p := ⟨u,t,v,c,s,o⟩) (rescope mid.1 (by rfl)) run
  obtain ⟨z,plan,run⟩ := returned run
  obtain ⟨xs,prior,ledger,own⟩ := reissue mid.1 (by rfl) plan
  have next : At w.text z := ⟨xs,prior,ledger⟩
  have current : SameTape w z.input := by
    rw [Parser.body] at plan
    obtain ⟨_,_,plan⟩ := returned plan
    cases Result.ok_injective plan;exact mid.2
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    exact expr z _ _ run next
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run;exact next
  | Property | PublicProperty | Clause | PublicClause =>
    exact named prior ledger own current run
  | Reserved => exact reserved z _ q run next
  | Binding => exact assignment z _ _ q run next

theorem bodies {x} (ok : Due w.text p (.Body x)) (tape : SameTape w p.input)
    (run : declarations.Parser.parse_body p w.text x = .ok q) : At w.text q := by
  rw [declarations.Parser.parse_body.eq_def] at run
  cases x with
  | Scope => exact row ok tape run
  | Property => exact property ok run
  | Head => exact finish_head ok run
  | Clause => exact finish_clause ok tape run
  | Assignment => exact finish_assignment p _ _ q run (Before.rest ok rfl)
  | Target => exact open_target p _ q run (Before.rest ok rfl)
  | More => exact more_targets p _ _ q run (Before.rest ok rfl)

end RustM4.ParserRoom.Registry.Pass
