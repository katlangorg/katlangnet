import Proofs.M4.SourceClauseArrivalRow

/-! Transfer the loan through precedence frames and settle each
expression in the actual order of parser dispatch. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Meter (Brisk current_when queued token_is tick brisk_run spread_progress call_progress
  brackets_progress prefix_moves)
open Journal (Keeps)
open scoped ParserRoom.Journal

theorem list {out lines} (h : Start w p q)
    (step : expression.Parser.parse_expression p (.List out lines) = .ok q) :
    Issued p (.Expr (.List out lines)) q := by
  rw [expression.Parser.parse_expression] at step
  obtain ⟨m,first,last⟩ := returned step
  exact h.pass (expression first) last rfl (by g_price_step) id id

theorem begin_expression {min} (h : Start w p q)
    (step : expression.Parser.begin_expression p min = .ok q) :
    Issued p (.Expr (.Expression min)) q := by
  rw [expression.Parser.begin_expression] at step
  obtain ⟨⟨b,m⟩,enter,step⟩ := returned step
  obtain ⟨cost,move,stopped⟩ := entered enter
  cases b
  · cases Result.ok_injective step
    exact h.stop rfl cost (by g_price_step) (stopped rfl)
  obtain ⟨u,first,step⟩ := returned step
  have before := cost.trans (expression first)
  split at step
  · obtain ⟨isNot,read,step⟩ := returned step
    cases isNot
    · exact h.pass before step rfl (by g_price_step) id id
    obtain ⟨t,current,kind⟩ := current_when read
    have stay : Tracked (stamp p.input) (stamp u.input) := by rw [queued first];exact move
    have lt := prefix_moves (stay.bound h.prior) current kind step
    exact paid ((monotone stay).trans_lt lt) rfl (before.trans (prefix_not _ _ step))
      (by g_price_step)
  exact h.pass before step rfl (by g_price_step) id id

private theorem with_minus {t} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (kind : t.kind = .Minus)
    {k : lexer.Token × reader.Reader → Result Parser}
    (call : Aeneas.Std.bind (reader.Reader.advance p.input) k = .ok q)
    (tail : ∀ t r, Keeps (stamp r) (k (t,r)))
    (work : Work p.tree p.stack 33 (Aeneas.Std.bind (reader.Reader.advance p.input) k)) :
    clock p.input < clock q.input ∧ Flow p.tree p.stack q.tree q.stack 33 :=
  ⟨tick ok current (by simp [kind]) tail q call,work _ call⟩

set_option maxHeartbeats 960000 in
theorem unary (h : Start w p q)
    (step : expression.Parser.unary p = .ok q) : Issued p (.Expr .Unary) q := by
  rw [expression.Parser.unary] at step
  obtain ⟨⟨b,m⟩,enter,step⟩ := returned step
  obtain ⟨cost,move,stopped⟩ := entered enter
  cases b
  · cases Result.ok_injective step
    exact h.stop rfl cost (by g_price_step) (stopped rfl)
  obtain ⟨minus,isMinus,step⟩ := returned step
  cases minus
  · obtain ⟨_,first,step⟩ := returned step
    obtain ⟨_,second,last⟩ := returned step
    exact h.pass ((cost.trans (expression first)).trans (expression second)) last
      rfl (by g_price_step) id id
  obtain ⟨t,current,kind⟩ := current_when isMinus
  have work := with_minus (p := m) (move.bound h.prior) current kind step
    (by
      intro _ _
      repeat' first
        | apply Journal.after_token | apply Journal.expr
        | apply Journal.placeholder | apply Journal.negate | parse_step)
    (by repeat' g_charge_step (first | apply Gauge.negate | g_value_step))
  exact paid ((monotone move).trans_lt work.1) rfl (cost.trans work.2) (by g_price_step)

theorem power (h : Start w p q) (run : expression.Parser.power p = .ok q) :
    Issued p (.Expr .Power) q := by
  rw [expression.Parser.power] at run
  obtain ⟨caret,yes,run⟩ := returned run
  cases caret
  · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by decide)
  obtain ⟨cont,_,run⟩ := returned run
  cases cont
  · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by decide)
  obtain ⟨t,current,kind⟩ := current_when yes
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,r⟩,take,run⟩ := returned run
  obtain ⟨_,first,last⟩ := returned run
  have moved := Meter.advance h.prior current (by simp [kind]) take
  have eq : q.input = r := (queued last).trans (queued first)
  rw [←eq] at moved
  exact paid moved rfl ((expression first).trans (expression last)) (by g_price_step)

theorem operators {min} (h : Start w p q)
    (run : expression.Parser.operators p min = .ok q) :
    Issued p (.Expr (.Operators min)) q := by
  rw [expression.Parser.operators] at run
  obtain ⟨t,current,run⟩ := returned run
  obtain ⟨prec,rank,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by g_price_step)
  next nonzero =>
    have live : t.kind ≠ .EndOfFile := by
      intro endToken
      rw [endToken] at rank
      exact nonzero (Result.ok_injective rank).symm
    split at run
    · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by g_price_step)
    obtain ⟨cont,_,run⟩ := returned run
    cases cont
    · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by g_price_step)
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,r⟩,take,run⟩ := returned run
    obtain ⟨m,first,run⟩ := returned run
    obtain ⟨u,second,run⟩ := returned run
    obtain ⟨_,_,last⟩ := returned run
    have moved := Meter.advance h.prior current live take
    split at second <;> (
      have eq : q.input = r := (queued last).trans ((queued second).trans (queued first))
      rw [←eq] at moved
      exact paid moved rfl (((expression first).trans (expression second)).trans (expression last))
        (by g_price_step))

set_option maxHeartbeats 960000 in
theorem comparison {first links previous op} (h : Start w p q)
    (call : expression.Parser.comparison p first links previous op = .ok q) :
    Issued p (.Expr (.Compare first links previous op)) q := by
  rw [expression.Parser.comparison.eq_def] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨r,a,v,d,s,o,lhs,vec,depth⟩,create,call⟩ := returned call
  have ready : Flow p.tree p.stack a s 1 ∧ Tracked (stamp p.input) (stamp r) := by
    cases links
    case some =>
      cases Result.ok_injective create
      exact ⟨(Flow.refl _ _).raise (by decide),Journal.Tracked.refl _⟩
    obtain ⟨⟨_,u⟩,left,create⟩ := returned create
    obtain ⟨⟨_,_⟩,make,create⟩ := returned create
    obtain ⟨_,_,create⟩ := returned create
    cases Result.ok_injective create
    exact ⟨(operand _ _ _ _ left).trans (spent (Meter.chain make) _),Journal.operand _ _ _ _ left⟩
  let m : Parser := ⟨r,a,v,d,s,o⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,u⟩,right,call⟩ := returned call
  obtain ⟨b,put,call⟩ := returned call
  have before : Flow p.tree p.stack b u.stack 1 :=
    (ready.1.trans (operand m _ _ _ right)).trans (spent (Meter.link put) _)
  have travel : Tracked (stamp p.input) (stamp u.input) :=
    ready.2.trans (Journal.operand m _ _ _ right)
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨t,current,call⟩ := returned call
  obtain ⟨prec,rank,call⟩ := returned call
  split at call
  case' isTrue yes =>
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨⟨_,v1⟩,take,call⟩ := returned call
      obtain ⟨_,save,call⟩ := returned call
      have live : t.kind ≠ .EndOfFile := by
        intro eof
        rw [eof] at rank
        have zero : prec = 0#usize := (Result.ok_injective rank).symm
        rw [zero] at yes
        exact (by decide : (0#usize : Usize) ≠ 5#usize) yes
      have lt := Meter.advance (travel.bound h.prior) current live take
      have eq : q.input = v1 := (queued call).trans (queued save)
      rw [←eq] at lt
      exact paid ((monotone travel).trans_lt lt) rfl
        ((before.trans (expression save)).trans (expression call)) (by g_price_step)
  all_goals
    exact h.closed rfl id
      (before.trans (chained (p := {u with tree := b}) (by intros;trivial) _ call))
      (by g_price_step)

private theorem resumed {u : Parser} {f : Result Parser}
    (push : Parser.expression p .Postfix = .ok u)
    (step : f = .ok q) (move : Brisk u.input f)
    (work : Work u.tree u.stack i f) (price : i ≤ 67) : Issued p (.Expr .Postfix) q := by
  have lt := brisk_run move step
  rw [queued push] at lt
  exact paid lt rfl ((expression push).trans (work _ step))
    (show (0 + i + 2 * (0 : Nat) : Nat) ≤ 0 + 67 by omega)

set_option maxHeartbeats 960000 in
theorem postfix_step (h : Start w p q) (run : expression.Parser.postfix p = .ok q) :
    Issued p (.Expr .Postfix) q := by
  rw [expression.Parser.postfix.eq_def] at run
  obtain ⟨cont,_,run⟩ := returned run
  cases cont
  · cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)
  obtain ⟨t,current,run⟩ := returned run
  obtain ⟨n,_,run⟩ := returned run
  cases kind : t.kind <;> rw [kind] at run
  case Star =>
    obtain ⟨spread,_,run⟩ := returned run
    cases spread
    · cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)
    obtain ⟨u,push,run⟩ := returned run
    refine resumed push run ?_ (Gauge.postfix_spread u n) (by decide)
    apply spread_progress (w := w) (t := t)
    · rw [queued push]; exact h.prior
    · rw [queued push]; exact current
    · simp [kind]
  case LParen | LBrace =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨call,_,run⟩ := returned run
    cases call
    · cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)
    obtain ⟨u,push,run⟩ := returned run
    refine resumed push run ?_ (Gauge.arguments u _) (by decide)
    refine call_progress (w := w) (t := t) ?_ ?_ (by simp [kind])
    · rw [queued push]; exact h.prior
    rw [queued push];exact current
  case LBracket =>
    obtain ⟨owned,_,run⟩ := returned run
    cases owned
    case true => cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)
    obtain ⟨u,push,run⟩ := returned run
    refine resumed push run ?_ (Gauge.fresh_brackets u _) (by decide)
    refine brackets_progress (w := w) (t := t) ?_ ?_ (by simp [kind])
    · rw [queued push]; exact h.prior
    rw [queued push];exact current
  case Colon | Dot =>
    obtain ⟨u,push,run⟩ := returned run
    refine resumed (i := 37) push run ?_ ?_ (by decide)
    · apply tick (w := w) (token := t)
      · rw [queued push];exact h.prior
      · rw [queued push];exact current
      · simp [kind]
      intro _ _
      repeat' first | apply Journal.expr | apply Journal.dot | parse_step
    repeat' g_charge_step (first | apply Gauge.dot | apply Gauge.expr)
  case Tilde =>
    obtain ⟨u,push,run⟩ := returned run
    exact h.closed rfl id ((expression push).trans (Gauge.reject_grace u _ run)) (by decide)
  all_goals cases Result.ok_injective run;exact h.closed rfl id (.refl _ _) (by decide)

theorem parse_expression {e} {v : Parser} {s : parser.Stack}
    (seen : Reached w v) (pop : parser.Stack.pop v.stack = .ok (some (.Expr e),s))
    (eq : p = {v with stack := s}) (h : Start w p q)
    (run : expression.Parser.parse_expression p e = .ok q) :
    Issued p (.Expr e) q := by
  have step := run
  rw [expression.Parser.parse_expression.eq_def] at step
  cases e with
  | List _ _ => exact list h run
  | More _ _ => exact more h (by rw [eq]; exact private_row seen (by rw [eq] at h; exact h.live) pop) step
  | Expression _ => exact begin_expression h step
  | Operators _ => exact operators h step
  | Compare _ _ _ _ => exact comparison h step
  | Unary => exact unary h step
  | Power => exact power h step
  | Primary => exact primary h step
  | Postfix => exact postfix_step h step
  | Binary left op => exact h.closed rfl id (binary p left op q step) (by g_price_step)
  | Negate op => exact h.closed rfl id (negate p op q step) (by g_price_step)
  | Body kind body start => exact h.closed rfl id (close_body p kind body start q step) (by g_price_step)
  | Brackets lhs items start =>
    exact h.closed rfl id (close_brackets p lhs items start q step) (by g_price_step)
  | Retired lhs op => exact h.closed rfl id (retired p lhs op q step) (by g_price_step)

end RustM4.Configured.SourceClauseArrival.Gauge
