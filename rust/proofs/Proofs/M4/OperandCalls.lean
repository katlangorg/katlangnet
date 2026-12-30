import Proofs.M4.OperandLaunch

/-! A member call keeps the fallback expression even on a hit.
A spread receiver supplies the first item of a newly built row.
Blocks passed on their own get a one-element row too. -/

namespace RustM4.ParserRoom.Operands

open Aeneas.Std katlang_kernel RustM3 parser RustM2

variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

theorem call_result {how args span} (run : expression.Parser.complete_call p how args span = .ok q)
    (ok : Valid p) (saved : SupplyOk p.tree how) : Valid q := by
  rw [expression.Parser.complete_call.eq_def] at run
  cases how with
  | Call =>
    cases args
    · simp at run
    obtain ⟨_,_,run⟩ := returned run
    refine chained ok ?_ q run
    exact saved
  | Member =>
    obtain ⟨_,_,run⟩ := returned run
    refine chained ok ?_ q run
    exact saved
  | SpreadReceiver =>
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨u,add,run⟩ := returned run
    obtain ⟨v,copy,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have row := bundle make
    have one := row.trans (put add (fun _ => saved.1.later row.grows))
    have move : Change p.tree v := by
      cases args
      · cases Result.ok_injective copy
        exact one
      exact one.trans (extend copy)
    refine chained (p := {p with tree := v}) (ok.move move) ?_ q run
    exact saved.2.later move.grows

theorem close_brackets {lhs items pos} (ok : Valid p) :
    Check (expression.Parser.close_brackets p lhs items pos) := by
  intro q run
  rw [expression.Parser.close_brackets] at run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases lhs with
  | none =>
    obtain ⟨_,_,run⟩ := returned run
    refine yield_node (p := {p with input := r}) ok ?_ q run
    exact trivial
  | some =>
    obtain ⟨_,get,run⟩ := returned run
    refine chained (p := {p with input := r}) ok ?_ q run
    exact (read get).1

theorem retired {pos} (ok : Valid p) : Check (expression.Parser.retired p n pos) := by
  intro q run
  rw [expression.Parser.retired] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,answer,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨u,add,run⟩ := returned run
  obtain ⟨_,get,run⟩ := returned run
  have move := bundle make
  have atId := last (p := {p with input := r}) ok answer
  have next := move.trans (put add (fun _ => atId.later move.grows))
  refine chained (p := {p with input := r,tree := u}) (ok.move next) ?_ q run
  exact (read get).1

private theorem singleton {key span t}
    (create : raw.Tree.emit a (.Block key) (some span) 0#usize = .ok (n,b))
    (make : raw.Tree.bundle b = .ok (out,c)) (add : raw.Tree.put c out n = .ok t) :
    Change a t := by
  obtain ⟨step,inside⟩ := emitted create (fun _ => trivial)
  have row := bundle make
  exact (step.trans row).trans (put add (fun _ => inside.later row.grows))

theorem close_body {kind body start} (ok : Valid p) (saved : DelimitedOk p.tree kind) :
    Check (expression.Parser.close_body p kind body start) := by
  intro q run
  rw [expression.Parser.close_body] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨r,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases kind with
  | Group =>
    obtain ⟨⟨_,_⟩,result,run⟩ := returned run
    cases Result.ok_injective run
    exact ok.store (group result)
  | Block =>
    refine yield_node (p := {p with input := r}) ok ?_ q run
    exact trivial
  | Arguments supp =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨v,args⟩,prep,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    have mid : Change p.tree v := by
      split at prep
      · obtain ⟨⟨_,_⟩,node,prep⟩ := returned prep
        obtain ⟨⟨_,_⟩,make,prep⟩ := returned prep
        obtain ⟨_,add,prep⟩ := returned prep
        cases Result.ok_injective prep
        exact singleton node make add
      obtain ⟨_,_,prep⟩ := returned prep
      cases Result.ok_injective prep
      exact .refl _
    exact call_result run (ok.move mid) (mid.supply saved)
  | Trailing supp =>
    obtain ⟨⟨_,_⟩,node,run⟩ := returned run
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    obtain ⟨_,add,run⟩ := returned run
    have mid := singleton node make add
    exact call_result run (ok.move mid) (mid.supply saved)

end RustM4.ParserRoom.Operands
