import Proofs.M4.Iteration

/-! `begin_open` pushes its scope again with the flag set, whatever it
reports. A duplicate or late declaration still reads its targets. When
no target follows, inside parentheses or not, the scope is the only new
frame and the tree is unchanged. Otherwise a fresh list belongs to the
first target, which waits above the scope.

`open_target` pushes the consumer of its target first. An ordinary
expression runs above that frame. A quoted URL needs no other frame,
because the production builds the call to `load` itself and returns
that node. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser parser.declarations

namespace SourceOpenFrame

variable {p q : Parser}

/-- Reporting a duplicate or late declaration can only change the reader. -/
private theorem noted {c : Bool} {x : Result reader.Reader}
    (run : (if c then do let r ← x; .ok {p with input := r} else .ok p) = .ok q) :
    ∃ r, q = {p with input := r} := by
  cases c
  · exact ⟨_,(Result.ok_injective run).symm⟩
  obtain ⟨r,_,run⟩ := returned run
  exact ⟨r,(Result.ok_injective run).symm⟩

private theorem scheduled {step : BodyStep} (run : Parser.body p step = .ok q) :
    ∃ s, katlang_kernel.parser.Stack.push p.stack (.Body step) = .ok s ∧
      q = {p with stack := s} := by
  rw [Parser.body] at run
  obtain ⟨s,push,run⟩ := returned run
  exact ⟨s,push,(Result.ok_injective run).symm⟩

/-- The flag records a faulty token. The form is a text either way. -/
private theorem quoted {t : lexer.Token} {f} (run : grammar.text_form t = .ok f) :
    ∃ x bad, f = .Text x bad := by
  rw [grammar.text_form] at run
  split at run
  · simp at run
  · simp at run
  exact ⟨_,_,(Result.ok_injective run).symm⟩

end SourceOpenFrame

open SourceOpenFrame

/-- The tree, result and stack after every successful call. No premise
excludes a declaration that is reported. The start of the list and the
text, fault flag and span of a quoted target are read from tokens and
stay existential. Nothing is claimed about the reader or the numbers. -/
theorem source_open_frame {p q : Parser} :
    (∀ s : ScopeState, opens.Parser.begin_open p s = .ok q →
      q.declarations = p.declarations ∧ q.result = p.result ∧
      ∃ stack, katlang_kernel.parser.Stack.push p.stack
          (.Body (.Scope {s with «open» := true})) = .ok stack ∧
        ((q.tree = p.tree ∧ q.stack = stack) ∨
          ∃ items start, raw.Tree.bundle p.tree = .ok (items,q.tree) ∧
            katlang_kernel.parser.Stack.push stack
              (.Body (.Target ⟨{s with «open» := true},start,items⟩)) = .ok q.stack)) ∧
    (∀ o : opens.OpenList, opens.Parser.open_target p o = .ok q →
      q.declarations = p.declarations ∧
      ∃ stack, katlang_kernel.parser.Stack.push p.stack (.Body (.More o)) = .ok stack ∧
        ((q.tree = p.tree ∧ q.result = p.result ∧
          katlang_kernel.parser.Stack.push stack (.Expr (.Expression 0#usize)) = .ok q.stack) ∨
         (q.stack = stack ∧ ∃ x bad span url a args b c callee d n,
            raw.Tree.emit p.tree (.Text x bad) (some span) 0#usize = .ok (url,a) ∧
            raw.Tree.bundle a = .ok (args,b) ∧ raw.Tree.put b args url = .ok c ∧
            raw.Tree.emit c .Load none 0#usize = .ok (callee,d) ∧
            raw.Tree.emit d (.Call callee args) (some span) 0#usize = .ok (n,q.tree) ∧
            q.result = some n))) := by
  refine ⟨fun s run => ?_,fun o run => ?_⟩
  · rw [opens.Parser.begin_open] at run
    obtain ⟨_,twice,run⟩ := returned run
    obtain ⟨_,rfl⟩ := noted twice
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,late,run⟩ := returned run
    obtain ⟨_,rfl⟩ := noted late
    obtain ⟨_,scope,run⟩ := returned run
    obtain ⟨_,push,rfl⟩ := scheduled scope
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨line,_,run⟩ := returned run
    cases line
    case' true =>
      obtain ⟨target,_,run⟩ := returned run
      cases target
      case true =>
        obtain ⟨⟨_,_⟩,make,run⟩ := returned run
        obtain ⟨_,above,rfl⟩ := scheduled run
        exact ⟨rfl,rfl,_,push,.inr ⟨_,_,make,above⟩⟩
    -- The line ends here, or its next token cannot start a target.
    all_goals
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨inside,_,run⟩ := returned run
      cases inside
      case' true => obtain ⟨_,_,run⟩ := returned run
      all_goals
        cases Result.ok_injective run
        exact ⟨rfl,rfl,_,push,.inl ⟨rfl,rfl⟩⟩
  rw [opens.Parser.open_target] at run
  obtain ⟨_,more,run⟩ := returned run
  obtain ⟨_,push,rfl⟩ := scheduled more
  obtain ⟨text,_,run⟩ := returned run
  cases text
  · obtain ⟨_,above,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,_,push,.inl ⟨rfl,rfl,above⟩⟩
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,form,run⟩ := returned run
  obtain ⟨_,_,rfl⟩ := quoted form
  obtain ⟨⟨_,_⟩,url,run⟩ := returned run
  obtain ⟨⟨_,_⟩,args,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  obtain ⟨⟨_,_⟩,callee,run⟩ := returned run
  obtain ⟨⟨_,_⟩,call,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨rfl,_,push,.inr ⟨rfl,_,_,_,_,_,_,_,_,_,_,_,url,args,put,callee,call,rfl⟩⟩

end RustM4.SourceAdmission
