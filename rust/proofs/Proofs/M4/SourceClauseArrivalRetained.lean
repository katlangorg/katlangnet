import Proofs.M4.SourceClauseArrivalTransfer

/-! Every retained body row is charged to a list continuation. Charges
for dropped buffers can be discarded. Neither recovery paths nor temporary
rows are treated as additional source input. -/

namespace RustM4.Configured.SourceClauseArrival.Buffers

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs
open SourceOwnedList (fields stored buffers Owned Spare Fresh Rests State Outputs Based encloses
  Ready plain done refused then_known then_skip then_scope then_drop)
open ParserRoom.Meter (width reserve)

open ParserRoom declarations

variable {u : Nat} {xs ys : List Action} {p q : Parser} {x : Action}

private theorem done_bill {step} (after : Machine.Pending q.stack ys) (call : step = .ok q)
    (charged : Leaves u [] step) : bill q.tree [] ys ≤ u := by
  obtain ⟨_,frames,_,paid⟩ := charged q call
  cases Uses.one_stack after frames
  exact paid

private theorem bodies {text step} (own : Owned p.tree [] (.Body step :: xs))
    (rest : Machine.Pending p.stack xs) (cap : bill p.tree [] (.Body step :: xs) ≤ u)
    (after : Machine.Pending q.stack ys)
    (run : declarations.Parser.parse_body p text step = .ok q) :
    bill q.tree [] ys ≤ u + Gauge.added (.Body step) := by
  obtain ⟨below,next⟩ := own.next
  rw [held_first] at cap
  have h : Held u p.tree p.stack _ xs := ⟨rest,next,cap⟩
  rw [declarations.Parser.parse_body.eq_def] at run
  cases step with
  | Scope => exact done_bill after run (row h below)
  | Assignment => exact done_bill after run (finish_assignment h)
  | Property => exact done_bill after run (property h)
  | Head => exact done_bill after run (finish_head h)
  | Clause => exact done_bill after run (finish_clause h)
  | Target => exact done_bill after run (open_target h below)
  | More => exact more_targets h after run

private theorem dispatched {text} (own : Owned p.tree [] (x :: xs))
    (rest : Machine.Pending p.stack xs) (cap : bill p.tree [] (x :: xs) ≤ u)
    (after : Machine.Pending q.stack ys) (run : Machine.dispatch text p x = .ok q) :
    bill q.tree [] ys ≤ u + Gauge.added x := by
  cases x with
  | Exit =>
    cases Result.ok_injective run
    cases Uses.one_stack after rest
    exact cap
  | Pattern task =>
    obtain ⟨tree,_,more,next,new⟩ := SourceAdmission.source_pattern_frame p text task q xs rest run
    cases Uses.one_stack after next
    have same : buffers (more ++ xs) = buffers xs := by
      clear next after
      induction more with
      | nil => rfl
      | cons x more ih =>
        have tail := ih fun y mem => new y (.tail _ mem)
        rcases new x (.head _) with rfl | ⟨_,rfl⟩ <;> exact tail
    unfold bill ids
    rw [same,tree]
    exact cap
  | Body => exact bodies own rest cap after run
  | Expr => exact done_bill after run (expressions own rest cap)

private theorem writes {w : Driver.SourceFile} (path : Gauge.Counted w p xs u) :
    bill p.tree [] xs ≤ u := by
  induction path with
  | start =>
    rw [w.start.allocated]
    exact le_rfl
  | @next m q s x xs ys k _ seen before rest run after ih =>
    obtain ⟨_,same,own⟩ := SourceOwnedList.reached seen
    cases Uses.one_stack same before
    exact dispatched (p := {m with stack := s}) own rest ih after run

def retained (a : raw.Tree) := reserve a (Bundles.owned a)

theorem covered (a : raw.Tree) (xs : List Action) : retained a ≤ bill a [] xs := by
  have eq : (stored a).map (·.val) = Bundles.owned a := by
    rw [stored,List.map_flatMap]
    rfl
  simp only [retained,bill,ids,List.nil_append,List.map_append,eq,reserve,List.sum_append]
  exact Nat.le_add_left _ _

theorem measure {t cap profile d} (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) :
    Meter.footprint d.tree + 2 * retained d.tree ≤ 190 * t.val.length + 131 := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,w,q,eq,_,_,path,ok,_,tree⟩ := Journal.clean_parse le read clean
    obtain ⟨xs,k,trace,_,_,_,i,credit,spent⟩ := Gauge.ledger path ok
    have cap := Meter.length_bound ((Journal.history path).bound (Meter.start_tape w))
    have high := credit.high
    have paid := (covered _ _).trans (writes trace)
    rw [←tree,←eq]
    unfold Gauge.total Meter.load at spent
    omega
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨zero,empty⟩ := (prior% MeterDocument ParserRoom.Meter.tokenless_prices) again blank
  unfold Meter.cells at zero
  have none : d.tree.bodies.val = [] := List.length_eq_zero_iff.mp (by omega)
  simp [empty,retained,Bundles.owned,none,reserve]

end RustM4.Configured.SourceClauseArrival.Buffers
