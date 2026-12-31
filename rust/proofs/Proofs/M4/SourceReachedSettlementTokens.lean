import Proofs.M4.SourceReachedSettlementNames

/-! Follow the marks through every action of the parser. Only a name and
the name after a dot need the token count. All other actions keep the
stored marks and never move the reader back. -/

namespace RustM4.Configured.SourceReachedSettlement.Marks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked Stamp stamp)
open scoped ParserRoom.Journal

variable {p q : Parser} {w : Driver.SourceFile} {a : List raw.Expr} {s : Stamp}

private theorem spelled (p : Parser) (tree : p.tree.nodes.val = a) (read : stamp p.input = s) :
    Goes w a s (grammar.Parser.name p) := by
  subst tree read
  exact spelling p

private theorem unmarked (p : Parser) (t pos att) (tree : p.tree.nodes.val = a)
    (read : stamp p.input = s) :
    Goes w a s (grammar.Parser.reference p t ⟨0#usize,0#usize⟩ pos att) := by
  subst tree read
  rintro ⟨_,q⟩ run on paid
  exact reference (n := p.input.at.val) run on paid (by simp)

local macro "plain_form" : tactic => `(tactic| first | assumption | (intro _ _ h; cases h))

local macro "tree_call" : tactic => `(tactic|
  first
  | (apply Marks.recover_operand; rfl)
  | (apply Marks.yield_node <;> [rfl; plain_form])
  | (apply Marks.unexpected; rfl)
  | (apply Marks.initial_star; rfl)
  | (apply Marks.prefix_not; rfl)
  | (apply Marks.junk; rfl)
  | (apply Marks.delimited; rfl)
  | (apply Marks.brackets; rfl)
  | (apply Marks.expr; rfl)
  | (apply Marks.postfix_spread; rfl)
  | (apply Marks.supply_args; rfl)
  | (apply Marks.complete_call; rfl)
  | (apply Marks.reject_grace; rfl))

local macro "read_call" : tactic => `(tactic|
  first
  | apply Journal.recover_operand
  | apply Journal.yield_node
  | apply Journal.unexpected
  | apply Journal.initial_star
  | apply Journal.prefix_not
  | apply Journal.junk
  | apply Journal.delimited
  | apply Journal.brackets
  | apply Journal.expr
  | apply Journal.postfix_spread
  | apply Journal.supply_args
  | apply Journal.complete_call
  | apply Journal.reject_grace)

local macro "goes_step" : tactic => `(tactic|
  first
  | (with_reducible apply Goes.done
     exact fun on paid => ⟨on,paid⟩)
  | with_reducible apply Goes.impossible
  | (with_reducible apply Goes.text
     intro _ _)
  | (with_reducible apply Goes.bind) <;> [(apply unmarked <;> rfl); port_arg]
  | (with_reducible apply Goes.bind) <;> [(apply Goes.call <;> [tree_call; read_call]); port_arg]
  | (with_reducible apply Goes.reader) <;> [((repeat' reader_step); done); port_arg]
  | (with_reducible apply Goes.skip
     port_arg)
  | (split <;> try contradiction)
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry]
  | (apply spelled <;> rfl)
  | (apply Goes.call <;> [tree_call; read_call]))

private theorem dot_name (p : Parser) (dot) (tree : p.tree.nodes.val = a)
    (read : stamp p.input = s) : Goes w a s (grammar.Parser.dot_name p dot) := by
  subst tree read
  rw [grammar.Parser.dot_name.eq_def]
  apply Goes.skip
  intro first
  apply Goes.skip
  intro b
  cases b
  case false =>
    simp only [Bool.false_eq_true,ite_false]
    repeat' goes_step
  apply Goes.skip
  intro b
  cases b
  case false =>
    simp only [Bool.false_eq_true,ite_false]
    repeat' goes_step
  rintro z run on paid
  obtain ⟨⟨run1,p1⟩,tilde,run⟩ := returned run
  obtain ⟨count,live,tree⟩ := run_paid tilde on
  have kept : Paid p1.tree.nodes.val p1.input.at.val := by
    rw [tree]
    exact paid.grow (Ext.refl _) (by change p.input.at.val ≤ _; omega)
  obtain ⟨b2,_,run⟩ := returned run
  cases b2
  · refine (?_ : Goes w p1.tree.nodes.val (stamp p1.input) _) _ run live kept
    repeat' goes_step
  obtain ⟨b3,_,run⟩ := returned run
  cases b3
  · refine (?_ : Goes w p1.tree.nodes.val (stamp p1.input) _) _ run live kept
    repeat' goes_step
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,r⟩,step,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,p2⟩,refer,run⟩ := returned run
  have moved := Journal.advance _ _ step
  have index : p1.input.at.val ≤ r.at.val := moved.index
  have := reference (n := p.input.at.val) refer (moved.bound live)
    (by change Paid p1.tree.nodes.val _; rw [tree]; exact paid) (by
      change p.input.at.val + run1.count.val + (0#usize).val ≤ r.at.val
      simp only [UScalar.ofNatCore_val_eq]
      omega)
  cases Result.ok_injective run
  exact this

private theorem dot (p : Parser) (receiver t) (tree : p.tree.nodes.val = a)
    (read : stamp p.input = s) : Goes w a s (expression.Parser.dot p receiver t) := by
  subst tree read
  rw [expression.Parser.dot.eq_def]
  repeat' first
    | (apply Goes.bind <;> [(apply dot_name <;> rfl); port_arg])
    | goes_step

private theorem primary (p : Parser) :
    Goes w p.tree.nodes.val (stamp p.input) (grammar.Parser.primary p) := by
  rw [grammar.Parser.primary.eq_def]
  repeat' goes_step

private theorem after_operand (p : Parser) :
    Goes w p.tree.nodes.val (stamp p.input) (expression.Parser.postfix p) := by
  rw [expression.Parser.postfix.eq_def]
  repeat' first
    | goes_step
    | (apply dot <;> rfl)

private theorem parse_expression (p : Parser) (step) :
    Goes w p.tree.nodes.val (stamp p.input) (expression.Parser.parse_expression p step) := by
  rw [expression.Parser.parse_expression.eq_def]
  cases step with
  | List => repeat' goes_step
  | More _ _ => exact Goes.call (more_items _ _ _ rfl) (Journal.more_items _ _ _)
  | Expression _ => exact Goes.call (begin_expression _ _ rfl) (Journal.begin_expression _ _)
  | Operators _ => exact Goes.call (next_operator _ _ rfl) (Journal.next_operator _ _)
  | Binary _ _ => exact Goes.call (combine _ _ _ rfl) (Journal.combine _ _ _)
  | Compare _ _ _ _ => exact Goes.call (compare_next _ _ _ _ _ rfl) (Journal.compare_next _ _ _ _ _)
  | Unary => exact Goes.call (unary _ rfl) (Journal.unary _)
  | Negate _ => exact Goes.call (negate _ _ rfl) (Journal.negate _ _)
  | Power => exact Goes.call (power _ rfl) (Journal.power _)
  | Postfix => exact after_operand _
  | Primary => exact primary _
  | Body _ _ _ => exact Goes.call (close_body _ _ _ _ rfl) (Journal.close_body _ _ _ _)
  | Brackets _ _ _ => exact Goes.call (close_brackets _ _ _ _ rfl) (Journal.close_brackets _ _ _ _)
  | Retired _ _ => exact Goes.call (retired _ _ _ rfl) (Journal.retired _ _ _)

private theorem dispatch {t x} (run : Machine.dispatch t p x = .ok q) :
    Step w p.tree.nodes.val (stamp p.input) q.tree.nodes.val (stamp q.input) := by
  cases x with
  | Expr f => exact parse_expression p f q run
  | Body f => exact Goes.call (parse_body _ _ _ rfl) (Journal.parse_body p t f) q run
  | Pattern f => exact Goes.call (parse_pattern _ _ _ rfl) (Journal.parse_pattern p t f) q run
  | Exit =>
    cases Result.ok_injective run
    exact fun on paid => ⟨on,paid⟩

private theorem reached (path : Reached w p) :
    OnTape w (stamp p.input) ∧ Paid p.tree.nodes.val p.input.at.val := by
  induction path with
  | start =>
    refine ⟨⟨rfl,?_⟩,[],by simp,?_,by simp,by simp⟩
    · rw [w.start.first]
      exact Nat.zero_le _
    rw [w.start.allocated]
    simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
      Arena.addBody,Arena.vacant,alloc.vec.Vec.new]
  | next _ _ _ step ih => exact dispatch step ih.1 ih.2

/-- The marks of one document fit into its text. -/
theorem parsed {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) :
    Paid d.tree.nodes.val (min t.val.length 2097152) := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨w,eq,_,_,_,q,seen,_,tree⟩ := actual le read
    obtain ⟨on,paid⟩ := reached seen
    rw [← tree,min_eq_left le,← eq]
    exact paid.grow (Ext.refl _) (on.2.trans w.start.short)
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  cases Result.ok_injective (again.symm.trans read)
  have zero := Meter.tokenless_cost again blank
  have none : d.tree.nodes.val = [] := by
    simp only [Meter.cells,TablesUsed] at zero
    exact List.length_eq_zero_iff.mp (by omega)
  rw [none]
  exact ⟨[],by simp,by simp,by simp,by simp⟩

end RustM4.Configured.SourceReachedSettlement.Marks
