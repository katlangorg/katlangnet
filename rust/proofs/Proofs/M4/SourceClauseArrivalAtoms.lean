import Proofs.M4.SourceClauseArrivalFinancing

/-! A clean primary pays back the outstanding loan. At a leading
declaration a successful recovery either uses a skipped token or emits
an error, even at a position where the opener allowed a binding. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Meter (advance queued current_when spelling_progress delimited_progress brackets_progress
  initial_star negation_progress junk_moves text_edge skipped)
variable {m : Parser}

private theorem recover_moves (h : Start w p q)
    (run : grammar.Parser.recover_operand p = .ok (true,q)) :
    clock p.input < clock q.input := by
  rw [grammar.Parser.recover_operand] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨ending,_,run⟩ := returned run
  obtain ⟨begins,_,run⟩ := returned run
  cases begins
  case' false =>
    cases ending
    case' false =>
      obtain ⟨forced,_,run⟩ := returned run
      cases forced
      case' false =>
        obtain ⟨continues,_,run⟩ := returned run
        cases continues
    case' true | false.true | false.false.true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨bad,after⟩,fill,run⟩ := returned run
      cases bad
      case some =>
        obtain ⟨_,hole,run⟩ := returned run
        cases Result.ok_injective run
        exact (prior% MeterRecover ParserRoom.Meter.substitute) h.prior fill hole
      have reset := Meter.no_fill h.prior fill
      subst after
  all_goals
    obtain ⟨star,_,run⟩ := returned run
    cases star
    case' true => try cases ending
    all_goals
      first
      | (obtain ⟨_,err,run⟩ := returned run
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         exact (Journal.refused err ((Journal.after_token _ _ _ hole).clean h.clean)).elim)
      | (obtain ⟨decl,_,run⟩ := returned run
         cases decl
         · cases Result.ok_injective run
         obtain ⟨⟨o,_⟩,fill,run⟩ := returned run
         cases o
         · obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,err,run⟩ := returned run
           obtain ⟨_,hole,run⟩ := returned run
           cases Result.ok_injective run
           exact (Journal.refused err ((Journal.after_token _ _ _ hole).clean h.clean)).elim
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         exact (prior% MeterRecover ParserRoom.Meter.substitute) h.prior fill hole)

theorem unexpected_moves {t} (ok : Journal.OnTape w (stamp p.input)) (hot : Hot p.input)
    (read : reader.Reader.current p.input = .ok t)
    (step : grammar.Parser.unexpected p t = .ok q) : clock p.input < clock q.input := by
  obtain ⟨_,current,live,close⟩ := hot
  cases Result.ok_injective (read.symm.trans current)
  have eof : lexer.Token.is t .EndOfFile = .ok false := by simpa [Layout.sameKind] using live
  rw [grammar.Parser.unexpected.eq_def] at step
  simp only [(prior% MeterUnexpected ParserRoom.Meter.not_owed) close,close,eof,bind_ok,Bool.false_eq_true,↓reduceIte] at step
  obtain ⟨u,handle,step⟩ := returned step
  obtain ⟨v,report,skip⟩ := returned handle
  have move := skipped ok read live (Journal.error _ _ _ _ report) skip
  exact move.trans_le (monotone (Journal.placeholder {p with input := u} _ _ step))

theorem fresh_brackets (p : Parser) (lhs) :
    Work p.tree p.stack 37 (expression.Parser.brackets p lhs) := by
  unfold expression.Parser.brackets
  repeat' g_charge_step g_storage_step

structure Stage (p m : Parser) : Prop where
  cost : Flow p.tree p.stack m.tree m.stack 1
  move : Tracked (stamp p.input) (stamp m.input)

theorem Stage.finish (before : Stage p m) (lt : clock m.input < clock q.input)
    (work : Flow m.tree m.stack q.tree q.stack i) (cap : i ≤ 98) :
    Issued p (.Expr .Primary) q :=
  paid ((monotone before.move).trans_lt lt) rfl (before.cost.trans work)
    (show (1 + i + 2 * (0 : Nat) : Nat) ≤ 32 + 67 by omega)

theorem Stage.other {t} (before : Stage p m) (h : Start w p q)
    (read : reader.Reader.current m.input = .ok t)
    (run : grammar.Parser.unexpected m t = .ok q) : Issued p (.Expr .Primary) q := by
  have work := before.cost.trans (unexpected _ _ _ run)
  by_cases lt : clock p.input < clock q.input
  · exact paid lt rfl work (by decide)
  refine h.closed rfl ?_ work (by decide)
  intro hot
  have wait : Meter.Start w p m := ⟨h.prior,h.live,before.move⟩
  have later : clock m.input ≤ clock q.input := monotone (Journal.unexpected _ _ _ run)
  obtain ⟨u,first,live,close⟩ := hot
  have still : Hot m.input :=
    ⟨u,Meter.still before.move (by have := wait.mono; omega) first,live,close⟩
  exact lt (wait.mono.trans_lt (unexpected_moves (before.move.bound h.prior) still read run))

theorem Stage.literal {t u f span} (before : Stage p m) (ok : Journal.OnTape w (stamp m.input))
    (current : reader.Reader.current m.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (take : reader.Reader.advance m.input = .ok (u,r))
    (edge : Ranked m.tree → Edge m.tree f 0)
    (run : expression.Parser.yield_node {m with input := r} f span 0#usize = .ok q) :
    Issued p (.Expr .Primary) q := by
  have lt := Meter.advance ok current live take
  have le : clock r ≤ clock q.input :=
    monotone (Journal.yield_node {m with input := r} _ _ _ _ run)
  exact before.finish (lt.trans_le le) (node (p := {m with input := r}) edge _ run) (by decide)

set_option maxHeartbeats 1600000 in
theorem primary (h : Start w p q)
    (run : grammar.Parser.primary p = .ok q) : Issued p (.Expr .Primary) q := by
  rw [grammar.Parser.primary.eq_def] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false =>
    have before : Stage p p := ⟨(Flow.refl _ _).raise (by decide),Journal.Tracked.refl _⟩
    have ok := h.prior
  case' true =>
    obtain ⟨⟨b,m⟩,recover,run⟩ := returned run
    have before : Stage p m := ⟨recover_operand _ _ recover,Journal.recover_operand _ _ recover⟩
    have ok := before.move.bound h.prior
    cases b
    case true =>
      cases Result.ok_injective run
      exact paid (recover_moves h recover) rfl before.cost (by decide)
  all_goals
    obtain ⟨t,current,run⟩ := returned run
    cases kind : t.kind <;> rw [kind] at run
    case Number =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      cases payload : t.payload <;> rw [payload] at run
      · simp at run
      · exact before.literal ok current (by simp [kind]) take (by intros; trivial) run
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      exact before.literal ok current (by simp [kind]) take (text_edge make) run
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,take,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact before.literal ok current (by simp [kind]) take (by intros; trivial) run
    case Identifier | Tilde =>
      exact before.finish (spelling_progress ok current (by simp [kind]) run)
        (identifier _ _ run) (by decide)
    case LParen | LBrace =>
      exact before.finish (delimited_progress ok current (by simp [kind]) _ run)
        (delimited _ _ _ run) (by decide)
    case LBracket =>
      exact before.finish (brackets_progress ok current (by simp [kind]) _ run)
        (fresh_brackets _ _ _ run) (by decide)
    case Star =>
      exact before.finish (initial_star ok current (by simp [kind]) run)
        (leading_star _ _ _ run) (by decide)
    case KeywordNot =>
      obtain ⟨_,report,run⟩ := returned run
      have move := Journal.error _ _ _ _ report
      have lt := negation_progress ok current (by simp [kind]) move run
      have spend := prefix_not _ _ run
      exact before.finish lt spend (by decide)
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact before.finish (junk_moves ok current (by simp [kind]) run)
        (junk _ _ _ _ run) (by decide)
    case KeywordOpen | Semicolon | Colon =>
      exact before.finish (junk_moves ok current (by simp [kind]) run)
        (junk _ _ _ _ run) (by decide)
    all_goals exact before.other h current run

end RustM4.Configured.SourceClauseArrival.Gauge
