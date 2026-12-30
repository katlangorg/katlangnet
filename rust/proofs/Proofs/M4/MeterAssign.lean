import Proofs.M4.MeterBindings
import Proofs.M4.MeterTargets

/-! Pay for the first binding and its output rows from the initial
advance. Every later pattern is paid for by a separate comma. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

theorem assignment {text t owner scope} {m : Parser} (h : Start w p q)
    (read : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (prior : Flow p.tree p.stack m.tree m.stack 0)
    (track : Tracked (stamp p.input) (stamp m.input))
    (run : assignments.Parser.assignment m text scope = .ok q) :
    Issued p (.Body (.Scope owner)) q := by
  rw [assignments.Parser.assignment.eq_def] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨targets,t1⟩,make,run⟩ := returned run
  obtain ⟨⟨first,z⟩,target,run⟩ := returned run
  obtain ⟨t2,save,run⟩ := returned run
  obtain ⟨⟨r,t3,v,d,s,o⟩,loop,run⟩ := returned run
  let before := { m with tree := t1 }
  have move : Tracked (stamp m.input) (stamp z.input) := Journal.assignment_target before _ _ target
  have lt : clock p.input < clock z.input := by
    by_cases earlier : clock p.input < clock m.input
    · exact earlier.trans_le (monotone move)
    have eq := Nat.le_antisymm (Nat.le_of_not_gt earlier) (monotone track)
    exact (monotone track).trans_lt
      (target_moves (p := before) (track.bound h.prior) (still track eq read) live target)
  have firstCost : Flow t1 m.stack z.tree z.stack 0 := assignment_target before _ _ target
  obtain ⟨i,more,bill⟩ := bindings text targets z.input t2 z.numbers z.declarations
    z.stack z.result _ loop (move.bound (track.bound h.prior))
  change 13 * clock z.input + i ≤ 13 * clock r at bill
  change Flow t2 z.stack t3 s i at more
  obtain ⟨⟨_,flag⟩,_,run⟩ := returned run
  obtain ⟨r1,report,run⟩ := returned run
  have held : Tracked (stamp r) (stamp r1) := by
    cases flag
    · cases Result.ok_injective report; exact .refl _
    obtain ⟨_,_,report⟩ := returned report
    exact Journal.error _ _ _ _ report
  obtain ⟨r2,eq,run⟩ := returned run
  have move2 : Tracked (stamp r1) (stamp r2) := Journal.expect _ _ _ eq
  obtain ⟨⟨_,_⟩,rows,run⟩ := returned run
  obtain ⟨u,push,last⟩ := returned run
  have proceed : Tracked (stamp r2) (stamp u.input) := Journal.plan _ _ _ push
  have later : clock r ≤ clock q.input := by
    rw [queued last]
    exact monotone ((held.trans move2).trans proceed)
  have cost := (((prior.trans ((parameters make).flow m.stack)).trans firstCost).trans
    ((pattern save).flow z.stack)).trans more
  have output := ((bundle rows).flow s).trans (plan push rfl)
  have spent : Flow p.tree p.stack q.tree q.stack (15+i+12+288) :=
    (cost.trans output).trans (expression last)
  refine h.settle (i := 15+i+12+288) id ?_ (by omega)
  intro xs stack
  obtain ⟨ys,after,work⟩ := spent _ stack
  refine ⟨ys,after,?_⟩
  intro valid
  rw [cons _ _ _ rfl]
  exact work valid

end RustM4.ParserRoom.Meter
