import Proofs.M4.SourceScheduledResolutionAsidePatterns
import Proofs.M4.AssignmentSchedule

/-! Assignments, clause groups and published bodies add blank rows and
table entries. None of them touches an address that was set aside. -/

namespace RustM4.Configured.SourceScheduledResolution.Aside.Pass

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root
open Targets.Pass (View)
open declarations

variable {F : Nat → Prop}
instance (priority := high) {α β : Type} :
    Register (reader.Reader × raw.Tree × α × β × parser.Stack × Option raw.Node) :=
  ⟨fun _ v => v.2.2.2.2.2⟩

instance (priority := high) {α β γ : Type} :
    Register (reader.Reader × raw.Tree × α × β × parser.Stack × Option raw.Node × γ) :=
  ⟨fun _ v => v.2.2.2.2.2.1⟩

theorem assignment_target (p : Parser) (text) :
    Stays F p.tree p.stack p.result (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' frame_step

private theorem targets (text id) : ∀ r t v d s o,
    Stays F t s o (declarations.assignments.Parser.assignment_loop r t v d s o text id) := by
  apply declarations.assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays F t s o (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact Moves.refl _ _ _
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have before : Moves F t s o u.tree u.stack u.result := assignment_target _ _ _ read
  have append : Moves F u.tree u.stack u.result a u.stack u.result := push_pattern _ push
  exact (before.trans append).trans (ih _ _ _ _ _ _ out run)

theorem assignment (p : Parser) (text) (scope : declarations.ScopeState) :
    Stays F p.tree p.stack p.result (declarations.assignments.Parser.assignment p text scope) := by
  intro q run start
  rw [declarations.assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,b⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,p1⟩,read,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  have first : Moves F p.tree p.stack p.result b p.stack p.result := pattern_vector _ alloc
  have next : Moves F b p.stack p.result p1.tree p1.stack p1.result := assignment_target {p with tree := b} _ _ read
  have add : Moves F p1.tree p1.stack p1.result t1 p1.stack p1.result := push_pattern _ put
  have rest : Moves F t1 p1.stack p1.result t s o := targets text id _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨p3,push,run⟩ := returned run
  have mid := rest (add (next (first start)))
  have scheduled : Valid F p3 := by
    refine body ?_ p3 push
    exact mid.move (bundle rows)
  exact expr scheduled (by trivial) run

private theorem restore (id n) : ∀ t first excess i,
    Returns (fun out => Change F t out.1)
      (assignments.Parser.recover_targets_loop t id n first excess i) := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i,
      Returns (fun out => Change F t out.1) (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i out run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact .refl _
  obtain ⟨item,_,run⟩ := returned run
  obtain ⟨⟨a,pos,b⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  refine Change.trans ?_ (ih a pos b j out run)
  cases k : item.binder <;> rw [k] at adjust
  case Collect =>
    cases first
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact .refl _
    obtain ⟨_,write,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact rebind write
  all_goals cases Result.ok_injective adjust;exact .refl _

theorem recover_targets (p : Parser) (id) :
    Stays F p.tree p.stack p.result (assignments.Parser.recover_targets p id) := by
  intro q run
  rw [assignments.Parser.recover_targets] at run
  obtain ⟨n,_,run⟩ := returned run
  obtain ⟨⟨t,first,excess⟩,loop,run⟩ := returned run
  have mid := restore (F := F) id n _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,adjust,run⟩ := returned run
  cases Result.ok_injective run
  cases excess
  · cases Result.ok_injective adjust;exact keep mid _ _
  obtain ⟨_,_,adjust⟩ := returned adjust
  cases Result.ok_injective adjust
  exact keep mid _ _

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Stays F p.tree p.stack p.result (assignments.Parser.add_targets_loop p text table id names distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i, Stays F p.tree p.stack p.result (loop p names distinct i))
  · frame_admissible
  intro loop ih p names distinct i
  dsimp only
  repeat' first | apply ih | frame_step

theorem add_targets (p : Parser) (text table id) :
    Stays F p.tree p.stack p.result (assignments.Parser.add_targets p text table id) := by
  unfold assignments.Parser.add_targets
  repeat' first | apply add_bindings | frame_step

theorem declare {a b i x} (call : raw.Tree.declare a i x = .ok b) : Change F a b := by
  rw [raw.Tree.declare] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Change.same rfl rfl rfl

theorem output_body {p q : Parser} {rows i}
    (call : declarations.Parser.output_body p rows = .ok (i,q)) :
    Moves F p.tree p.stack p.result q.tree q.stack q.result := by
  rw [declarations.Parser.output_body] at call
  obtain ⟨single,_,call⟩ := returned call
  cases single
  case' some =>
    obtain ⟨e,_,call⟩ := returned call
    cases k : e.form <;> rw [k] at call
    case Block =>
      cases Result.ok_injective call
      exact Moves.refl _ _ _
  all_goals
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    cases Result.ok_injective call
    exact keep (allocate make) _ _

theorem property (p : Parser) (text scope spelling pub marker rows) :
    Stays F p.tree p.stack p.result (declarations.Parser.property p text scope spelling pub marker rows) := by
  intro q run start
  rw [declarations.Parser.property.eq_def] at run
  obtain ⟨⟨i,u⟩,make,run⟩ := returned run
  have mid := output_body (F := F) make
  obtain ⟨⟨v,_⟩,adjust,run⟩ := returned run
  have same : v.tree = u.tree ∧ v.stack = u.stack ∧ v.result = u.result := by
    cases marker
    · cases Result.ok_injective adjust;exact ⟨rfl,rfl,rfl⟩
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨⟨_,_⟩,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust;exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,put,run⟩ := returned run
  cases Result.ok_injective run
  have kept : Moves F p.tree p.stack p.result v.tree v.stack v.result := by
    rw [same.1,same.2.1,same.2.2]
    exact mid
  exact (kept start).move (declare put)

theorem update_group {a id c back}
    (edit : groups.Tree.clauses_mut a id = .ok (c,back)) (next : raw.Clauses)
    : Change F a (back next) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice id = .ok (a.groups.val[id.val]?,a.groups.slice.set_opt id) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at edit
  cases hit : a.groups.val[id.val]? with
  | none => simp [hit] at edit
  | some g =>
    rw [hit] at edit
    cases Result.ok_injective edit
    exact Change.same rfl rfl rfl

theorem finish_assignment (p : Parser) (text) (a : assignments.Assignment) :
    Stays F p.tree p.stack p.result (assignments.Parser.finish_assignment p text a) := by
  intro q run start
  rw [assignments.Parser.finish_assignment] at run
  obtain ⟨⟨collects,p1⟩,recover,run⟩ := returned run
  obtain ⟨written,_,run⟩ := returned run
  obtain ⟨⟨distinct,p2⟩,add,run⟩ := returned run
  have mid : Moves F p.tree p.stack p.result p2.tree p2.stack p2.result :=
    Moves.trans (recover_targets p _ _ recover) (add_targets p1 _ _ _ _ add)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  have ready := mid.trans (keep ((allocate make).trans (declare decl)) p2.stack p2.result)
  cases written
  · cases Result.ok_injective run; exact ready start
  cases distinct
  · cases Result.ok_injective run; exact ready start
  obtain ⟨count,_,run⟩ := returned run
  cases count
  · cases Result.ok_injective run; exact ready start
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    cases collects
    case true => cases Result.ok_injective run;exact ready start
    simp only [Bool.false_eq_true,↓reduceIte] at run
    split at run
    case isFalse => cases Result.ok_injective run;exact ready start
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ready start

theorem family_ref {a s z id index} :
    Stays F a s z (raw.Tree.declare a id (.Clauses index)) :=
  onTree fun hit => declare hit

theorem finish_clause (p : Parser) (pending) :
    Stays F p.tree p.stack p.result (groups.Parser.finish_clause p pending) := by
  intro q run start
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,u⟩,create,run⟩ := returned run
  have mid := output_body (F := F) create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨clauses,_⟩,edit,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,_,run⟩ := returned run
  have saved := (mid start).move (update_group edit {clauses with branches,marker})
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact saved
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  split at run
  case isFalse =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact saved
  split at run
  · split at run <;> cases Result.ok_injective run <;> exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact saved

theorem check_arities (p : Parser) (id ref output) :
    Stays F p.tree p.stack p.result (groups.Parser.check_arities p id ref output) := by
  unfold groups.Parser.check_arities
  repeat' frame_step

theorem complete_group (p : Parser) (id) :
    Stays F p.tree p.stack p.result (groups.Parser.complete_group p id) := by
  intro q run
  rw [groups.Parser.complete_group] at run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨c,_⟩,edit,run⟩ := returned run
      cases Result.ok_injective run
      exact keep (update_group edit {c with grouping := .Ordinary}) _ _
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact Moves.refl _ _ _
    obtain ⟨_,args,run⟩ := returned run
    have mid := check_arities (F := F) _ _ _ _ _ args
    exact Moves.trans mid (check_arities _ _ _ _ _ run)

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    Stays F t s o (groups.Parser.complete_groups_loop r t v c s o b table place items opens n i) := by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, Stays F t s o (loop r t v c s o i))
  · frame_admissible
  intro loop ih r t v c s o i
  dsimp only
  repeat' first | apply ih | apply complete_group | apply family_ref | frame_step

theorem complete_groups (p : Parser) (scope) :
    Stays F p.tree p.stack p.result (groups.Parser.complete_groups p scope) := by
  unfold groups.Parser.complete_groups
  repeat' first | apply close_groups | frame_step

end RustM4.Configured.SourceScheduledResolution.Aside.Pass
