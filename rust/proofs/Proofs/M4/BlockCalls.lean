import Proofs.M4.BlockAnswers

/-! A delimited body that serves as an argument belongs to a call
node. Only a group and a braced expression can publish a block in
the result register. -/

namespace RustM4.ParserRoom.Blocks

open Aeneas.Std katlang_kernel RustM3 parser

open expression

variable {p q : Parser} {xs : List Action}

theorem complete_call {supply args span}
    (run : expression.Parser.complete_call p supply args span = .ok q) (ok : Sound p.tree xs) :
    Done p.stack xs q := by
  rw [expression.Parser.complete_call.eq_def] at run
  cases supply
  case Call =>
    cases args
    · simp at run
    obtain ⟨_,_,run⟩ := returned run
    exact chained run ok (fun _ h => nomatch h) fun _ _ h => nomatch h
  case Member =>
    obtain ⟨_,_,run⟩ := returned run
    exact chained run ok (fun _ h => nomatch h) fun _ _ h => nomatch h
  obtain ⟨⟨out,_⟩,make,run⟩ := returned run
  obtain ⟨u,add,run⟩ := returned run
  obtain ⟨v,copy,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have rest : Writes u v out.val := by
    cases args
    · cases Result.ok_injective copy;exact .refl _ _
    exact extend copy
  have valid := ((temporary make ((put add).writes.trans rest)).stable _).sound ok
  have done := chained run valid (fun _ h => nomatch h) fun _ _ h => nomatch h
  exact done

theorem close_body {kind id start}
    (ok : Sound p.tree (.Expr (.Body kind id start) :: xs))
    (run : expression.Parser.close_body p kind id start = .ok q) :
    Done p.stack xs q := by
  rw [expression.Parser.close_body] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases kind with
  | Group =>
    obtain ⟨⟨_,_⟩,result,run⟩ := returned run
    cases Result.ok_injective run
    have answer := group ok result
    exact ⟨rfl,answer.1,fun _ => answer.2.register⟩
  | Block =>
    apply yielded (p := {p with input := r}) run ok.tail _ (fun _ _ h => nomatch h)
    intro i h
    cases h
    exact ok.release (List.mem_append_left _ (.head _))
  | Arguments =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨v,_⟩,prep,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    have mid : Stable p.tree v := by
      split at prep
      · obtain ⟨⟨_,_⟩,node,prep⟩ := returned prep
        obtain ⟨⟨_,_⟩,make,prep⟩ := returned prep
        obtain ⟨_,add,prep⟩ := returned prep
        cases Result.ok_injective prep
        exact (emit node).trans (temporary make (put add).writes).stable
      obtain ⟨_,_,prep⟩ := returned prep
      cases Result.ok_injective prep
      exact .refl _
    have done := complete_call run ((mid _).sound ok.tail)
    exact done
  | Trailing =>
    obtain ⟨⟨_,_⟩,node,run⟩ := returned run
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨_,add,run⟩ := returned run
    have mid := (emit node).trans (temporary make (put add).writes).stable
    have done := complete_call run ((mid _).sound ok.tail)
    exact done

theorem retired {n pos} (ok : Sound p.tree xs)
    (run : expression.Parser.retired p n pos = .ok q) :
    Done p.stack xs q := by
  rw [expression.Parser.retired] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,add,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have valid := ((temporary make (put add).writes).stable _).sound ok
  have done := chained run valid (fun _ h => nomatch h) fun _ _ h => nomatch h
  exact done

end RustM4.ParserRoom.Blocks
