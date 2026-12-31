import Proofs.M4.SourceScheduledResolutionAsideCalls

/-! Only the step that reads a dot sets addresses aside. The receiver
and every suspended operand were stored before. -/

namespace RustM4.Configured.SourceScheduledResolution.Aside

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root
open expression
variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

variable {F : Nat → Prop}
theorem text {token f} (call : grammar.text_form token = .ok f) : Children F a f := by
  rw [grammar.text_form] at call
  cases h : token.payload <;> rw [h] at call
  · simp at call
  · simp at call
  cases Result.ok_injective call
  exact trivial

set_option maxHeartbeats 960000 in
theorem primary (start : Valid F p) : Check F (grammar.Parser.primary p) := by
  intro q run
  rw [grammar.Parser.primary] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false => have state := start
  case' true =>
    obtain ⟨⟨b,s⟩,recover,run⟩ := returned run
    have state := recover_operand recover start
    cases b
    case true => cases Result.ok_injective run;exact state
  all_goals
    obtain ⟨t,_,run⟩ := returned run
    cases kind : t.kind <;> rw [kind] at run
    case Number =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases h : t.payload <;> rw [h] at run
      · simp at run
      · refine yield_node ?_ ?_ q run <;> first | exact state | trivial
      simp at run
    case StringLiteral =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,make,run⟩ := returned run
      refine yield_node ?_ ?_ q run
      · exact state
      exact text make
    case KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      refine yield_node ?_ ?_ q run <;> first | exact state | trivial
    case Identifier | Tilde => exact identifier state _ run
    case Star => exact initial_star state _ run
    case KeywordNot =>
      obtain ⟨_,_,run⟩ := returned run
      exact prefix_not (by exact state) _ run
    case LParen | LBrace => refine delimited state ?_ q run; trivial
    case LBracket => refine brackets state ?_ q run; simp
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact junk state _ run
    case KeywordOpen | Semicolon | Colon => exact junk state _ run
    all_goals exact unexpected state _ run

theorem dot_name {t names} (run : grammar.Parser.dot_name p t = .ok (names,q))
    (current : Valid F p) : ∃ G, Valid G q ∧ (∀ n, Inside F p.tree n → Inside G q.tree n) ∧
      ∀ pair, names = some pair → G pair.2.val := by
  rw [grammar.Parser.dot_name] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  case' true =>
    obtain ⟨attached,_,run⟩ := returned run
    cases attached
    case true =>
      obtain ⟨⟨_,_⟩,marks,run⟩ := returned run
      have prior := tildes marks current
      obtain ⟨same,_,_⟩ := Uses.Expr.tildes marks
      obtain ⟨has,_,run⟩ := returned run
      cases has
      case' true =>
        obtain ⟨equal,_,run⟩ := returned run
        cases equal
        case true =>
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,_,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨⟨_,_⟩,read,run⟩ := returned run
          cases Result.ok_injective run
          obtain ⟨le,ok,low⟩ := fallback read prior
          refine ⟨_,ok,fun n h => Inside.beyond ?_ le,by rintro _ h; cases h; exact low⟩
          exact (congrArg (fun t => Inside F t n) same).mpr h
      all_goals
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨F,prior,fun n h => (congrArg (fun t => Inside F t n) same).mpr h,by simp⟩
  all_goals
    obtain ⟨has,_,run⟩ := returned run
    cases has
    case true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,read,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨le,ok,low⟩ := fallback read current
      exact ⟨_,ok,fun _ h => Inside.beyond h le,by rintro _ h; cases h; exact low⟩
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨F,current,fun _ h => h,by simp⟩
    cases Result.ok_injective run
    exact ⟨F,current,fun _ h => h,by simp⟩

theorem dot {receiver token} (current : Valid F p) (here : Inside F p.tree receiver) :
    Returns (fun q => ∃ G, Valid G q) (expression.Parser.dot p receiver token) := by
  intro q run
  rw [expression.Parser.dot] at run
  obtain ⟨same,_,run⟩ := returned run
  cases same
  case' false =>
    obtain ⟨decl,_,run⟩ := returned run
    cases decl
    case true =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨F,current⟩
  case' true =>
    obtain ⟨leads,_,run⟩ := returned run
    cases leads
    case' true =>
      obtain ⟨decl,_,run⟩ := returned run
      cases decl
      case true =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨F,current⟩
  all_goals
    obtain ⟨⟨o,u⟩,named,run⟩ := returned run
    obtain ⟨G,mid,moved,found⟩ := dot_name named current
    cases o with
    | none => cases Result.ok_injective run; exact ⟨G,mid⟩
    | some pair =>
      have low := found pair rfl
      rcases pair with ⟨_,_⟩
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨supply,route,run⟩ := returned run
      have slot : SupplyOk G u.tree supply := by
        split at route <;> cases Result.ok_injective route
        all_goals exact ⟨moved _ here,low⟩
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact ⟨G,arguments mid slot _ run⟩
      exact ⟨G,call_result run mid slot⟩

private theorem again (h : Valid F p) (inside : Inside F p.tree n)
    (call : Parser.expression p .Postfix = .ok q) : Valid F q ∧ Inside F q.tree n := by
  rw [Parser.expression] at call
  obtain ⟨_,step,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨h.push step trivial,inside⟩

theorem postfix_step (current : Valid F p) :
    Returns (fun q => ∃ G, Valid G q) (expression.Parser.postfix p) := by
  intro q run
  rw [expression.Parser.postfix] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ⟨F,current⟩
  obtain ⟨t,_,run⟩ := returned run
  obtain ⟨n,answer,run⟩ := returned run
  have atId := last current answer
  cases kind : t.kind <;> rw [kind] at run
  case Star =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      obtain ⟨wait,live⟩ := again current atId push
      exact ⟨F,spread wait live _ run⟩
    cases Result.ok_injective run;exact ⟨F,current⟩
  case LParen | LBrace =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      obtain ⟨wait,live⟩ := again current atId push
      exact ⟨F,arguments wait (by exact live) _ run⟩
    cases Result.ok_injective run;exact ⟨F,current⟩
  case LBracket =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact ⟨F,current⟩
    obtain ⟨_,push,run⟩ := returned run
    obtain ⟨wait,live⟩ := again current atId push
    exact ⟨F,brackets wait (by simpa using live) _ run⟩
  case Colon =>
    obtain ⟨u,push,run⟩ := returned run
    obtain ⟨still,there⟩ := again current atId push
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨m,remove,run⟩ := returned run
    have live := strip {u with input := r} still.tree n m remove there
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case' isTrue =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨v,plan,run⟩ := returned run
        have wait : Valid F v := by
          refine schedule ?_ ?_ v plan
          · exact still
          exact live
        exact ⟨F,expr wait (by trivial) run⟩
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨F,still.store ⟨.refl _,fun _ => live⟩⟩
  case Dot =>
    obtain ⟨u,push,run⟩ := returned run
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨still,there⟩ := again current atId push
    exact dot (p := {u with input := r}) still there _ run
  case Tilde =>
    obtain ⟨_,push,run⟩ := returned run
    exact ⟨F,reject_grace (again current atId push).1 _ run⟩
  all_goals cases Result.ok_injective run;exact ⟨F,current⟩

theorem expressions {step} (ok : Valid F p) (saved : Saved F p.tree (.Expr step))
    (run : expression.Parser.parse_expression p step = .ok q) : ∃ G, Valid G q := by
  rw [expression.Parser.parse_expression.eq_def] at run
  cases step with
  | List =>
    obtain ⟨mid,save,run⟩ := returned run
    exact ⟨F,expr (expr ok (by trivial) save) (by trivial) run⟩
  | More => exact ⟨F,more ok _ run⟩
  | Expression => exact ⟨F,begin_expression ok _ run⟩
  | Operators => exact ⟨F,operators ok _ run⟩
  | Binary => exact ⟨F,binary ok (by exact saved) _ run⟩
  | Compare => exact ⟨F,compare ok (by exact saved) _ run⟩
  | Unary => exact ⟨F,unary ok _ run⟩
  | Negate => exact ⟨F,negate ok _ run⟩
  | Power => exact ⟨F,power ok _ run⟩
  | Postfix => exact postfix_step ok _ run
  | Primary => exact ⟨F,primary ok _ run⟩
  | Body => exact ⟨F,close_body ok (by exact saved) _ run⟩
  | Brackets => exact ⟨F,close_brackets ok (by exact saved) _ run⟩
  | Retired => exact ⟨F,retired ok (by exact saved) _ run⟩

end RustM4.Configured.SourceScheduledResolution.Aside
