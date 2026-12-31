import Proofs.M4.SourceReachedSettlementTerms

/-! Patterns, declarations and open lists add no marks. -/

namespace RustM4.Configured.SourceReachedSettlement.Marks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open parser.declarations

theorem hole {a} (p : Parser) (into) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.hole p into) := by
  subst same
  rw [patterns.Parser.hole.eq_def]
  repeat' parse_tree

theorem missing_pattern {a} (p : Parser) (into) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.missing_pattern p into) := by
  subst same
  rw [patterns.Parser.missing_pattern.eq_def]
  repeat' first
    | apply hole | parse_tree

theorem consume_postfix {a} (p : Parser) (kind) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.consume_postfix p kind) := by
  subst same
  rw [patterns.Parser.consume_postfix.eq_def]
  repeat' first | parse_tree

theorem pattern_binding {a} (p : Parser) (text into «name» binder) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.binding p text into «name» binder) := by
  subst same
  rw [patterns.Parser.binding.eq_def]
  repeat' parse_tree

theorem schedule_pattern {a} (p : Parser) (task) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.schedule_pattern p task) := by
  subst same
  rw [patterns.Parser.schedule_pattern.eq_def]
  repeat' parse_tree

theorem identifier_pattern {a} (p : Parser) (text into) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.identifier_pattern p text into) := by
  subst same
  rw [patterns.Parser.identifier_pattern.eq_def]
  repeat' first
    | apply schedule_pattern | apply consume_postfix | apply pattern_binding
    | parse_tree

theorem negative_pattern {a} (p : Parser) (into) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.negative_pattern p into) := by
  subst same
  rw [patterns.Parser.negative_pattern.eq_def]
  repeat' first | apply hole | parse_tree

theorem graced_pattern {a} (p : Parser) (text into) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.graced_pattern p text into) := by
  subst same
  rw [patterns.Parser.graced_pattern.eq_def]
  repeat' first
    | apply consume_postfix | apply pattern_binding
    | apply hole | apply schedule_pattern | parse_tree

theorem collecting {a} (p : Parser) (text into) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.collecting p text into) := by
  subst same
  rw [patterns.Parser.collecting.eq_def]
  repeat' first
    | apply pattern_binding | apply hole
    | apply consume_postfix | apply schedule_pattern | parse_tree

theorem pattern_item {a} (p : Parser) (into) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.pattern_item p into) := by
  subst same
  rw [patterns.Parser.pattern_item.eq_def]
  repeat' first | apply schedule_pattern | parse_tree

theorem atom {a} (p : Parser) (text into) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.atom p text into) := by
  subst same
  rw [patterns.Parser.atom.eq_def]
  repeat' first
    | apply identifier_pattern | apply missing_pattern | apply negative_pattern
    | apply collecting | apply schedule_pattern | apply pattern_item | apply graced_pattern
    | parse_tree

theorem pattern_close {a} (p : Parser) (into items start errors) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.pattern_close p into items start errors) := by
  subst same
  rw [patterns.Parser.pattern_close.eq_def]
  repeat' parse_tree

theorem parse_pattern {a} (p : Parser) (text step) (same : p.tree.nodes.val = a) :
    Keeps a (patterns.Parser.parse_pattern p text step) := by
  subst same
  rw [patterns.Parser.parse_pattern.eq_def]
  repeat' first | apply atom | apply pattern_item | apply pattern_close | parse_tree

theorem output_body {a} (p : Parser) (rows) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.output_body p rows) := by
  subst same
  rw [declarations.Parser.output_body.eq_def]
  repeat' parse_tree

theorem store_property {a} (p : Parser) (text owner «name» «public» marker rows) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.property p text owner «name» «public» marker rows) := by
  subst same
  rw [declarations.Parser.property.eq_def]
  repeat' first | apply output_body | parse_tree

theorem output_marker {a} (p : Parser) («name» clause) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.output_marker p «name» clause) := by
  subst same
  rw [declarations.Parser.output_marker.eq_def]
  repeat' first | parse_tree

theorem begin_head {a} (p : Parser) (table slot seenFirst close «public») (same : p.tree.nodes.val = a) :
    Keeps a (groups.Parser.begin_head p table slot seenFirst close «public») := by
  subst same
  rw [groups.Parser.begin_head.eq_def]
  repeat' first | apply plan | apply pattern_item | parse_tree

theorem named {a} (p : Parser) (text owner «public» close) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.named p text owner «public» close) := by
  subst same
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply output_marker | apply plan | apply expr | apply begin_head | parse_tree

theorem reserved_literal {a} (p : Parser) («end») (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.reserved_literal p «end») := by
  subst same
  rw [declarations.Parser.reserved_literal.eq_def]
  repeat' first | parse_tree

theorem begin_open {a} (p : Parser) (owner) (same : p.tree.nodes.val = a) :
    Keeps a (opens.Parser.begin_open p owner) := by
  subst same
  rw [opens.Parser.begin_open.eq_def]
  repeat' first | apply plan | parse_tree

theorem check_arities {a} (p : Parser) (id reference output) (same : p.tree.nodes.val = a) :
    Keeps a (groups.Parser.check_arities p id reference output) := by
  subst same
  rw [groups.Parser.check_arities.eq_def]
  repeat' first | parse_tree

theorem complete_group {a} (p : Parser) (id) (same : p.tree.nodes.val = a) :
    Keeps a (groups.Parser.complete_group p id) := by
  subst same
  rw [groups.Parser.complete_group.eq_def]
  repeat' first
    | apply check_arities | parse_tree

private theorem complete_groups_loop (b i p b1 b2 n) :
    ∀ r t v d s o i1, Keeps t.nodes.val
      (groups.Parser.complete_groups_loop r t v d s o b i p b1 b2 n i1) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b i p b1 b2 n
    (motive := fun loop => ∀ r t v d s o i1, Keeps t.nodes.val (loop r t v d s o i1))
  · frame_admissible
  intro loop ih r t v d s o i1
  dsimp only
  repeat' first | apply ih | apply complete_group | parse_tree

theorem complete_groups {a} (p : Parser) (owner) (same : p.tree.nodes.val = a) :
    Keeps a (groups.Parser.complete_groups p owner) := by
  subst same
  rw [groups.Parser.complete_groups.eq_def]
  repeat' first | apply complete_groups_loop | parse_tree

theorem assignment_target {a} (p : Parser) (text) (same : p.tree.nodes.val = a) :
    Keeps a (assignments.Parser.assignment_target p text) := by
  subst same
  rw [assignments.Parser.assignment_target.eq_def]
  repeat' first | parse_tree

theorem assignment_loop (text targets) :
    ∀ r t v d s o, Keeps t.nodes.val (assignments.Parser.assignment_loop r t v d s o text targets) := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text targets
    (motive := fun loop => ∀ r t v d s o, Keeps t.nodes.val (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o
  dsimp only
  repeat' first | apply ih | apply assignment_target | parse_tree

theorem assignment {a} (p : Parser) (text owner) (same : p.tree.nodes.val = a) :
    Keeps a (assignments.Parser.assignment p text owner) := by
  subst same
  rw [assignments.Parser.assignment.eq_def]
  repeat' first
    | apply assignment_target | apply assignment_loop | apply plan | apply expr
    | parse_tree

theorem read_row {a} (p : Parser) (text owner) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.row p text owner) := by
  subst same
  rw [declarations.Parser.row.eq_def]
  repeat' first
    | apply complete_groups | apply plan | apply consume_postfix | apply begin_open
    | apply expr | apply named | apply reserved_literal | apply assignment | parse_tree

theorem open_error {a} (p : Parser) (reason node) (same : p.tree.nodes.val = a) :
    Keeps a (opens.Parser.open_error p reason node) := by
  subst same
  rw [opens.Parser.open_error.eq_def]
  repeat' parse_tree

private theorem check_target_loop (p) :
    ∀ node {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.check_target_loop p node) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ node {a}, p.tree.nodes.val = a → Keeps a (loop node))
  · frame_admissible
  intro loop ih node a same
  subst same
  dsimp only
  repeat' first | apply ih | parse_tree

theorem check_target {a} (p : Parser) (text node) (same : p.tree.nodes.val = a) :
    Keeps a (opens.Parser.check_target p text node) := by
  subst same
  rw [opens.Parser.check_target.eq_def]
  repeat' first | apply check_target_loop | apply open_error | parse_tree

theorem ungrace {a} (p : Parser) (node) (same : p.tree.nodes.val = a) :
    Keeps a (opens.Parser.ungrace p node) := by
  subst same
  rw [opens.Parser.ungrace.eq_def]
  repeat' first | apply open_error | parse_tree

private theorem normalize_open_loop0 :
    ∀ (p : Parser) path root {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.normalize_open_loop0 p path root) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path root {a}, p.tree.nodes.val = a → Keeps a (loop p path root))
  · frame_admissible
  intro loop ih p path root a same
  subst same
  dsimp only
  repeat' first | apply ih | apply open_error | parse_tree

private theorem normalize_open_loop1 (path) :
    ∀ (p : Parser) target i {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.normalize_open_loop1 p path target i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) target i {a}, p.tree.nodes.val = a → Keeps a (loop p target i))
  · frame_admissible
  intro loop ih p target i a same
  subst same
  dsimp only
  repeat' first | apply ih | apply ungrace | parse_tree

theorem normalize_open {a} (p : Parser) (node) (same : p.tree.nodes.val = a) :
    Keeps a (opens.Parser.normalize_open p node) := by
  subst same
  rw [opens.Parser.normalize_open.eq_def]
  repeat' first
    | apply normalize_open_loop0 | apply ungrace | apply normalize_open_loop1
    | parse_tree

private theorem more_targets_loop0 (b dest) :
    ∀ i r t v d s o, Keeps t.nodes.val (opens.Parser.more_targets_loop0 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop0.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps t.nodes.val (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_tree

private theorem more_targets_loop1 (text dest) :
    ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.more_targets_loop1 j p text dest) := by
  apply opens.Parser.more_targets_loop1.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (loop j p))
  · frame_admissible
  intro loop ih j p a same
  subst same
  dsimp only
  repeat' first | apply ih | apply check_target | parse_tree

private theorem more_targets_loop2 (b dest) :
    ∀ i r t v d s o, Keeps t.nodes.val (opens.Parser.more_targets_loop2 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps t.nodes.val (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_tree

private theorem more_targets_loop3 (text dest) :
    ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.more_targets_loop3 j p text dest) := by
  apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (loop j p))
  · frame_admissible
  intro loop ih j p a same
  subst same
  dsimp only
  repeat' first | apply ih | apply check_target | parse_tree

private theorem more_targets_loop4 (b dest) :
    ∀ i r t v d s o, Keeps t.nodes.val (opens.Parser.more_targets_loop4 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps t.nodes.val (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_tree

private theorem more_targets_loop5 (text dest) :
    ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.more_targets_loop5 j p text dest) := by
  apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (loop j p))
  · frame_admissible
  intro loop ih j p a same
  subst same
  dsimp only
  repeat' first | apply ih | apply check_target | parse_tree

private theorem more_targets_loop6 (b dest) :
    ∀ i r t v d s o, Keeps t.nodes.val (opens.Parser.more_targets_loop6 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps t.nodes.val (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_tree

private theorem more_targets_loop7 (text dest) :
    ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.more_targets_loop7 j p text dest) := by
  apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (loop j p))
  · frame_admissible
  intro loop ih j p a same
  subst same
  dsimp only
  repeat' first | apply ih | apply check_target | parse_tree

private theorem more_targets_loop9 (b dest) :
    ∀ i r t v d s o, Keeps t.nodes.val (opens.Parser.more_targets_loop9 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps t.nodes.val (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_tree

private theorem more_targets_loop10 (text dest) :
    ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.more_targets_loop10 j p text dest) := by
  apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (loop j p))
  · frame_admissible
  intro loop ih j p a same
  subst same
  dsimp only
  repeat' first | apply ih | apply check_target | parse_tree

private theorem more_targets_loop11 (b dest) :
    ∀ i r t v d s o, Keeps t.nodes.val (opens.Parser.more_targets_loop11 i r t v d s o b dest) := by
  apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
    (motive := fun loop => ∀ i r t v d s o, Keeps t.nodes.val (loop i r t v d s o))
  · frame_admissible
  intro loop ih i r t v d s o
  dsimp only
  repeat' first | apply ih | apply normalize_open | parse_tree

private theorem more_targets_loop12 (text dest) :
    ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (opens.Parser.more_targets_loop12 j p text dest) := by
  apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
    (motive := fun loop => ∀ j (p : Parser) {a}, p.tree.nodes.val = a → Keeps a (loop j p))
  · frame_admissible
  intro loop ih j p a same
  subst same
  dsimp only
  repeat' first | apply ih | apply check_target | parse_tree

theorem more_targets {a} (p : Parser) (text list) (same : p.tree.nodes.val = a) :
    Keeps a (opens.Parser.more_targets p text list) := by
  subst same
  rw [opens.Parser.more_targets.eq_def]
  repeat' first
    | apply plan | apply more_targets_loop0 | apply more_targets_loop1
    | apply more_targets_loop2 | apply more_targets_loop3 | apply more_targets_loop4
    | apply more_targets_loop5 | apply more_targets_loop6 | apply more_targets_loop7
    | apply more_targets_loop9 | apply more_targets_loop10
    | apply more_targets_loop11 | apply more_targets_loop12 | parse_tree

theorem open_target {a} (p : Parser) (list) (same : p.tree.nodes.val = a) :
    Keeps a (opens.Parser.open_target p list) := by
  subst same
  rw [opens.Parser.open_target.eq_def]
  repeat' first | apply plan | apply yield_node | apply expr | parse_tree

theorem finish_clause {a} (p : Parser) (pending) (same : p.tree.nodes.val = a) :
    Keeps a (groups.Parser.finish_clause p pending) := by
  subst same
  rw [groups.Parser.finish_clause.eq_def]
  repeat' first | apply output_body | parse_tree

theorem signature {a} (p : Parser) (text root «name») (same : p.tree.nodes.val = a) :
    Keeps a (signatures.Parser.signature p text root «name») := by
  subst same
  rw [signatures.Parser.signature.eq_def]
  repeat' parse_tree

theorem find_family {a} (p : Parser) (start) (same : p.tree.nodes.val = a) :
    Keeps a (groups.Parser.find_family p start) := by
  subst same
  rw [groups.Parser.find_family.eq_def]
  repeat' parse_tree

theorem finish_head {a} (p : Parser) (text start) (same : p.tree.nodes.val = a) :
    Keeps a (groups.Parser.finish_head p text start) := by
  subst same
  rw [groups.Parser.finish_head.eq_def]
  repeat' first
    | apply signature | apply output_marker
    | apply find_family | apply plan | apply expr | parse_tree

private theorem add_targets_loop (text table targets) :
    ∀ (p : Parser) seen distinct i {a}, p.tree.nodes.val = a → Keeps a
      (assignments.Parser.add_targets_loop p text table targets seen distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table targets
    (motive := fun loop => ∀ (p : Parser) seen distinct i {a}, p.tree.nodes.val = a → Keeps a (loop p seen distinct i))
  · frame_admissible
  intro loop ih p seen distinct i a same
  subst same
  dsimp only
  repeat' first | apply ih | parse_tree

theorem add_targets {a} (p : Parser) (text table targets) (same : p.tree.nodes.val = a) :
    Keeps a (assignments.Parser.add_targets p text table targets) := by
  subst same
  rw [assignments.Parser.add_targets.eq_def]
  repeat' first | apply add_targets_loop | parse_tree

theorem recover_targets {a} (p : Parser) (targets) (same : p.tree.nodes.val = a) :
    Keeps a (assignments.Parser.recover_targets p targets) := by
  subst same
  rw [assignments.Parser.recover_targets.eq_def]
  repeat' parse_tree

theorem finish_assignment {old} (p : Parser) (text a) (same : p.tree.nodes.val = old) :
    Keeps old (assignments.Parser.finish_assignment p text a) := by
  subst same
  rw [assignments.Parser.finish_assignment.eq_def]
  repeat' first | apply recover_targets | apply add_targets | parse_tree

theorem parse_body {a} (p : Parser) (text step) (same : p.tree.nodes.val = a) :
    Keeps a (declarations.Parser.parse_body p text step) := by
  subst same
  rw [declarations.Parser.parse_body.eq_def]
  cases step with
  | Scope => apply read_row; rfl
  | Property => apply store_property; rfl
  | Head => apply finish_head; rfl
  | Clause => apply finish_clause; rfl
  | Assignment => apply finish_assignment; rfl
  | Target => apply open_target; rfl
  | More => apply more_targets; rfl

end RustM4.Configured.SourceReachedSettlement.Marks
