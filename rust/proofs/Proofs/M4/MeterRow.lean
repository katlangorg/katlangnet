import Proofs.M4.MeterNamed
import Proofs.M4.MeterAssign
import Proofs.M4.MeterGroups

/-! At a row boundary an unmarked expression starts without
reading ahead. A head-free nonterminator justifies the loan for
that expression. A named declaration or an open pays by advancing. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations Journal

private theorem no_head (read : reader.Reader.head v = .ok .None)
    (tr : Tracked (stamp r) (stamp v)) (equal : clock v = clock r) :
    reader.Reader.declares r = .ok false := by
  have tape : v.tape = r.tape := tr.tape
  rw [reader.Reader.head,tape,same_index tr equal] at read
  rw [reader.Reader.declares,layout.Tape.declares,read]
  simp

private theorem no_rows {scope closing} (h : Start w p q)
    (step : groups.Parser.complete_groups p closing = .ok q) :
    Issued p (.Body (.Scope scope)) q := by
  obtain ⟨spent,same⟩ := Meter.complete_groups step
  exact h.closed rfl id (show Flow p.tree p.stack q.tree q.stack 0 by
    rw [same];exact spent.flow _) (by price_step)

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
    have cost := Meter.plan run rfl
    exact h.closed rfl id cost (by price_step)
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
    have applied := Meter.consume _ _ _ suf
    have a1 : Tracked (stamp r) (stamp r1) := Journal.advance r _ take
    have a2 : Tracked (stamp r1) (stamp z.input) := Journal.consume_postfix _ _ _ suf
    exact ⟨applied,(a1.trans a2).trans (Journal.error _ _ _ _ err)⟩
  let m : Parser := ⟨u,t,v,c,s,o⟩
  have mid := move1.trans prep.2
  obtain ⟨head,seen,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true =>
    exact h.within (m := m) current live prep.1 mid (Journal.begin_open _ _ _ run)
      (fun ok read hot => begin_progress ok read hot run) (Meter.begin_open m _ _ run)
      (by decide) rfl id
  obtain ⟨p1,schedule,run⟩ := returned run
  have state : Flow p.tree p.stack p1.tree p1.stack 0 := prep.1.trans (Meter.plan schedule rfl)
  have last : Tracked (stamp u) (stamp p1.input) := Journal.plan m _ _ schedule
  have tr := mid.trans last
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    refine h.again state run rfl id (by price_step) ?_
    intro equal
    have later : clock u ≤ clock q.input := by rw [queued run];exact monotone last
    have start := monotone mid
    exact ⟨token,current,live,close,no_head seen mid (by omega)⟩
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact h.closed rfl id state (by price_step)
  | Property | PublicProperty | Clause | PublicClause =>
    exact h.within (m := p1) current live state tr (Journal.named p1 _ _ _ _ _ run)
      (fun ok read hot => named_progress ok read hot run) (Meter.named p1 _ _ _ _ _ run)
      (by decide) rfl id
  | Reserved =>
    exact h.closed rfl id (state.trans (Meter.reserved_literal p1 _ _ run)) (by price_step)
  | Binding => exact Meter.assignment h current live state tr run

end RustM4.ParserRoom.Meter
