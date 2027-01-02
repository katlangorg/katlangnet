import Proofs.M4.SourceClauseArrivalOpen

/-! Opening a declaration reserves an ordinary list. As for an
assignment, its head no longer reserves any dot copies. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations
open Meter (token_not named_progress queued)
open Journal (Keeps)
open scoped ParserRoom.Journal

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text start) :
    Work p.tree p.stack 48 (groups.Parser.finish_head p text start) := by
  unfold groups.Parser.finish_head
  repeat' g_charge_step (first
    | apply signature | apply output_marker | apply find_family | g_storage_step)

theorem begin_head (p : Parser) (table pos first close pub) :
    Work p.tree p.stack 63 (groups.Parser.begin_head p table pos first close pub) := by
  unfold groups.Parser.begin_head
  repeat' g_charge_step (first | apply pattern_item | g_storage_step)

theorem named (p : Parser) (text scope pub close) :
    Work p.tree p.stack 63 (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' g_charge_step (first | apply begin_head | apply output_marker | g_storage_step)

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
      (Meter.target_moves (p := before) (track.bound h.prior) (still track eq read) live target)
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
  have cost := (((prior.trans (spent (Meter.parameters make) m.stack)).trans firstCost).trans
    (spent (Meter.pattern save) z.stack)).trans more
  have output := (spent (Meter.bundle rows) s).trans (plan push rfl)
  have bill' : Flow p.tree p.stack q.tree q.stack (15+i+12+34) :=
    (cost.trans output).trans (expression last)
  rintro xs stack units ⟨valid,ready,k,owed,bound⟩
  rw [cons _ _ _ rfl,owed.zero h.live id] at bound
  obtain ⟨ys,after,work⟩ := bill' _ stack
  obtain ⟨post,safe,le⟩ := work valid ready.rest
  simp only [fee] at bound
  exact ⟨ys,after,post,.inl safe,0,.clear,by simp only [added]; omega⟩

private theorem no_rows {scope closing} (h : Start w p q)
    (step : groups.Parser.complete_groups p closing = .ok q) :
    Issued p (.Body (.Scope scope)) q := by
  obtain ⟨spent,same⟩ := Meter.complete_groups step
  exact h.closed rfl id (show Flow p.tree p.stack q.tree q.stack 0 by
    rw [same];exact Gauge.spent spent _) (by g_price_step)

private theorem before_row {r v : reader.Reader} {f : Result reader.Reader}
    (hold : Keeps (stamp r) f) (step : f = .ok v) : Tracked (stamp r) (stamp v) :=
  hold _ step

set_option maxHeartbeats 960000 in
theorem row {text scope} (h : Start w p q)
    (run : declarations.Parser.row p text scope = .ok q) :
    Issued p (.Body (.Scope scope)) q := by
  rw [declarations.Parser.row.eq_def] at run
  obtain ⟨token,current,run⟩ := returned run
  obtain ⟨eof,endCheck,run⟩ := returned run
  cases eof
  case true => exact no_rows h run
  have live := token_not endCheck
  obtain ⟨closer,close,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨place,root⟩,_,run⟩ := returned run
    cases root
    · exact no_rows (closing := {scope with place := place}) h run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have cost := Gauge.plan run rfl
    exact h.closed rfl id cost (by g_price_step)
  obtain ⟨r,sep,run⟩ := returned run
  have move1 : Tracked (stamp p.input) (stamp r) := by
    refine before_row ?_ sep
    repeat' parse_step
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have prep : Flow p.tree p.stack t s 0 ∧ Tracked (stamp r) (stamp u) := by
    cases grace
    · cases Result.ok_injective move;exact ⟨Flow.refl _ _,.refl _⟩
    obtain ⟨⟨_,r1⟩,take,move⟩ := returned move
    obtain ⟨⟨_,z⟩,suf,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    obtain ⟨_,err,move⟩ := returned move
    cases Result.ok_injective move
    have applied := Gauge.consume _ _ _ suf
    have a1 : Tracked (stamp r) (stamp r1) := Journal.advance r _ take
    have a2 : Tracked (stamp r1) (stamp z.input) := Journal.consume_postfix _ _ _ suf
    exact ⟨applied,(a1.trans a2).trans (Journal.error _ _ _ _ err)⟩
  let m : Parser := ⟨u,t,v,c,s,o⟩
  have mid := move1.trans prep.2
  obtain ⟨head,seen,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true =>
    exact Gauge.opening (m := m) h current live prep.1 mid run
  obtain ⟨p1,schedule,run⟩ := returned run
  have state : Flow p.tree p.stack p1.tree p1.stack 0 := prep.1.trans (Gauge.plan schedule rfl)
  have last : Tracked (stamp u) (stamp p1.input) := Journal.plan m _ _ schedule
  have tr := mid.trans last
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    refine h.again state run rfl id (by g_price_step) ?_
    exact fun _ => ⟨token,current,live,close⟩
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact h.closed rfl id state (by g_price_step)
  | Property | PublicProperty | Clause | PublicClause =>
    exact h.within (m := p1) current live state tr (Journal.named p1 _ _ _ _ _ run)
      (fun ok read hot => named_progress ok read hot run) (Gauge.named p1 _ _ _ _ _ run)
      (by g_price_step) rfl id
  | Reserved =>
    exact h.closed rfl id (state.trans (Gauge.reserved_literal p1 _ _ run)) (by g_price_step)
  | Binding => exact Gauge.assignment h current live state tr run

theorem parse_body {text task} (h : Start w p q)
    (run : declarations.Parser.parse_body p text task = .ok q) :
    Issued p (.Body task) q := by
  rw [declarations.Parser.parse_body.eq_def] at run
  cases task with
  | Scope scope => exact row h run
  | Target targets => exact target h run
  | More targets => exact more_targets h run
  | Assignment a => exact h.closed rfl id (finish_assignment p text a q run) (by g_price_step)
  | Head start => exact h.closed rfl id (finish_head p text start q run) (by g_price_step)
  | Clause pending => exact h.closed rfl id (finish_clause p pending q run) (by g_price_step)
  | Property owner spelling pub marker rows =>
    exact h.closed rfl id (property p text owner spelling pub marker rows q run) (by g_price_step)

end RustM4.Configured.SourceClauseArrival.Gauge
