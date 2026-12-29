import Proofs.M4.BlockFlow

/-! A quoted target synthesizes the call immediately. An ordinary
target lets an expression precede the same consuming frame. -/

namespace RustM4.ParserRoom.Blocks.Pass

open Aeneas.Std katlang_kernel RustM3 parser declarations

theorem open_target {p q : Parser} {list}
    (h : Tail p.tree p.stack false) (run : opens.Parser.open_target p list = .ok q) :
    Active q := by
  rw [opens.Parser.open_target] at run
  obtain ⟨mid,first,run⟩ := returned run
  have move : Tail mid.tree mid.stack true := Tail.plan first h rfl rfl
  obtain ⟨quoted,_,run⟩ := returned run
  cases quoted
  · exact Tail.active (Tail.expr run move rfl rfl rfl rfl)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  obtain ⟨⟨_,_⟩,add,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,node,run⟩ := returned run
  have write := (emit url).trans ((temporary add (put push).writes).stable.trans (emit node))
  obtain ⟨_,prior,ok,t⟩ := move.move write
  have ans := yielded run ok (fun _ h => nomatch h) fun _ _ h => nomatch h
  exact ans.active prior t

theorem begin_open (p : Parser) (scope : ScopeState) :
    Stays p.tree p.stack (opens.Parser.begin_open p scope) := by
  unfold opens.Parser.begin_open
  repeat' silent_step

end RustM4.ParserRoom.Blocks.Pass
