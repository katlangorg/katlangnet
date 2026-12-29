import Proofs.M4.UseHead
import Proofs.M4.UseAnswers

/-! Every open list keeps its temporary items ordinary. A quoted
target emits a load call over a fresh argument bundle. An unquoted
target schedules an expression for the same consuming frame. -/

namespace RustM4.ParserRoom.Uses.Pass

open Aeneas.Std katlang_kernel RustM3 parser declarations

theorem target {p q : Parser} {a list}
    (call : Parser.body p (.Target list) = .ok q)
    (make : raw.Tree.bundle a = .ok (list.items,p.tree)) (h : Tail a p.stack false) :
    Tail q.tree q.stack false := by
  obtain ⟨xs,stack,ok,t⟩ := h
  obtain ⟨grown,items⟩ := ok.bundle make
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  have move := grown.safe.push (x := .Body (.Target list)) rfl rfl items
  exact ⟨_,Targets.pushed stack push,move.safe,t.prepend rfl rfl⟩

theorem begin_open (p : Parser) (scope : ScopeState) :
    Stays p.tree p.stack (opens.Parser.begin_open p scope) := by
  unfold opens.Parser.begin_open
  repeat' first
    | (apply start_rows;intro i b make q run t;exact target run make t)
    | silent_step

theorem open_target {p q : Parser} {list}
    (h : Start p (.Body (.Target list))) (run : opens.Parser.open_target p list = .ok q) :
    Active q := by
  rw [opens.Parser.open_target] at run
  obtain ⟨mid,first,run⟩ := returned run
  have move : Tail mid.tree mid.stack true := by
    obtain ⟨xs,stack,t,ok,_⟩ := h
    rw [Parser.body] at first
    obtain ⟨_,push,first⟩ := returned first
    cases Result.ok_injective first
    have items := ok.pop.frame ok.held
    have queued := ok.pop.safe.push (x := .Body (.More list)) rfl rfl items
    exact ⟨_,Targets.pushed stack push,queued.safe,t.prepend rfl rfl⟩
  obtain ⟨quoted,_,run⟩ := returned run
  cases quoted
  · exact Tail.active (Tail.expr run move rfl rfl rfl rfl (fun _ => rfl))
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,form,run⟩ := returned run
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  obtain ⟨⟨_,_⟩,add,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨⟨_,_⟩,node,run⟩ := returned run
  obtain ⟨xs,stack,ok,t⟩ := move
  obtain ⟨leaf,bare⟩ := Uses.text form ⟨mid.tree,xs,[]⟩
  obtain ⟨written,item⟩ := ok.ordinary url leaf (by simp [bare])
  obtain ⟨grown,dest⟩ := written.safe.bundle add
  have appended := grown.safe.add push dest.1 (grown.node item)
  obtain ⟨done,callee⟩ := appended.safe.ordinary node trivial (by simp [Blocks.block])
  have answer := yielded run done.safe ⟨callee,done.bundle (appended.bundle dest)⟩
    (List.nil_subset _)
  exact answer.active stack t

end RustM4.ParserRoom.Uses.Pass
