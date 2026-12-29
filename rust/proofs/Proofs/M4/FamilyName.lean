import Proofs.M4.FamilyHeader

/-! A named declaration interns its spelling before choosing the
property or clause route. Marking a property leaves any earlier
family link in that symbol intact. -/

namespace RustM4.ParserRoom.Registry.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

open declarations

variable {p q : Parser} {w : Driver.SourceFile}

theorem named {scope : ScopeState} {pub close xs}
    (prior : Machine.Pending p.stack xs) (ok : Checked w.text p xs)
    (own : scope.table.val ∈ levels xs) (tape : SameTape w p.input)
    (run : declarations.Parser.named p w.text scope pub close = .ok q) : At w.text q := by
  rw [declarations.Parser.named.eq_def] at run
  obtain ⟨u,move,run⟩ := returned run
  have before : Machine.Pending u.stack xs ∧ Checked w.text u xs ∧ SameTape w u.input := by
    cases pub
    · cases Result.ok_injective move;exact ⟨prior,ok,tape⟩
    obtain ⟨⟨_,_⟩,take,move⟩ := returned move
    cases Result.ok_injective move
    exact ⟨prior,ok,(tape.advance take).2⟩
  obtain ⟨_,token,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,intern,run⟩ := returned run
  obtain ⟨⟨x,back⟩,lookup,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨propertyBit,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  have up := (symbol intern).trans (mark (y := {x with property := propertyBit}) lookup rfl)
  let v := {u with input := r, declarations := back {x with property := propertyBit}}
  have valid : Checked w.text v xs := up.move before.2.1
  cases close
  case some => exact begin_head (p := v) before.1 valid own run
  obtain ⟨⟨_,mid⟩,marker,run⟩ := returned run
  obtain ⟨tree,stack,tables⟩ := output_marker (p := v) marker
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,add,run⟩ := returned run
  obtain ⟨z,plan,run⟩ := returned run
  have ready : At w.text z := by
    rw [Parser.body] at plan
    obtain ⟨_,push,plan⟩ := returned plan
    cases Result.ok_injective plan
    have old : Machine.Pending mid.stack xs := by rw [stack];exact before.1
    rw [tree] at add
    refine ⟨_,Targets.pushed old push,?_⟩
    simp only [tables]
    exact ⟨valid.slots,⟨(before.2.2.current token).source,valid.tasks⟩,bundle add valid.written⟩
  exact expr z _ q run ready

end RustM4.ParserRoom.Registry.Pass
