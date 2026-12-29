import Proofs.M4.UseCalls

/-! A group can return a block. An argument or a trailing body
instead releases the block for use by a new call. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser
open Blocks (consumes produces future reserved direct Typed Register Available)

variable {p q : Parser} {a b : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {r : Option raw.Node} {c d : Bool}

open Journal (Clean stamp)
open Blocks (read_body)

theorem one_argument {id : raw.Body} {n pos out mid}
    (ok : Safe ⟨a,xs,[]⟩) (use : Space.body ⟨a,xs,[]⟩ id.val)
    (free : Blocks.Free a xs id.val)
    (node : raw.Tree.emit a (.Block id) pos 0#usize = .ok (n,b))
    (make : raw.Tree.bundle b = .ok (out,mid)) {last}
    (add : raw.Tree.put mid out n = .ok last) :
    Progress ⟨a,xs,[]⟩ ⟨last,xs,[]⟩ ∧ Space.bundle ⟨last,xs,[]⟩ out := by
  obtain ⟨first,val⟩ := ok.ordinary node use (by
    intro i mem
    cases List.mem_singleton.mp mem
    exact ⟨free,by simp⟩)
  obtain ⟨next,dest⟩ := first.safe.bundle make
  have final := next.safe.add add dest.1 (next.node val)
  exact ⟨(first.trans next).trans final,final.bundle dest⟩

theorem close_body {kind id start}
    (ok : Safe ⟨p.tree,.Expr (.Body kind id start) :: xs,[]⟩)
    (run : expression.Parser.close_body p kind id start = .ok q)
    (clean : Clean (stamp q.input)) : Done p.stack xs q := by
  rw [expression.Parser.close_body] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have free : Blocks.Free p.tree xs id.val :=
    ok.sound.release (List.mem_append_left _ (.head _))
  have valid := ok.pop.frame ok.held
  cases kind with
  | Group =>
    obtain ⟨⟨n,t⟩,result,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨rfl,?_⟩
    change Safe ⟨t,xs,held t (some n)⟩
    rw [held_some]
    exact grouped ok result
  | Block =>
    have keep := ok.transfer (v := [id.val]) (by simp [Blocks.waiting,Blocks.future])
    exact yielded (p := {p with input := r}) run keep.safe (keep.frame ok.held) (fun _ m => m)
  | Arguments =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨v,out⟩,prep,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    have mid : Progress ⟨p.tree,xs,[]⟩ ⟨v,xs,[]⟩ ∧ Space.bundle ⟨v,xs,[]⟩ out := by
      split at prep
      · obtain ⟨⟨_,_⟩,node,prep⟩ := returned prep
        obtain ⟨⟨_,_⟩,make,prep⟩ := returned prep
        obtain ⟨_,add,prep⟩ := returned prep
        cases Result.ok_injective prep
        exact one_argument ok.pop.safe valid.2 free node make add
      obtain ⟨_,read,prep⟩ := returned prep
      cases Result.ok_injective prep
      exact ⟨ok.pop.safe.same,Space.output valid.2 (read_body read)⟩
    exact complete_call (p := {p with input := r, tree := v}) run clean mid.1.safe
      (mid.1.supply valid.1) mid.2
  | Trailing =>
    obtain ⟨⟨_,_⟩,node,run⟩ := returned run
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨v,add,run⟩ := returned run
    obtain ⟨good,out⟩ := one_argument ok.pop.safe valid.2 free node make add
    exact complete_call (p := {p with input := r, tree := v}) run clean good.safe
      (good.supply valid.1) out

end RustM4.ParserRoom.Uses
