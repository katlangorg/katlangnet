import Proofs.M4.SourceOwnedListExpressions

/-! An open list holds its own targets until it ends. Both of its jobs sit
directly on the scope that contains the list. Each way out of the list has
its own extracted copy of the two loops, which rewrite and check targets. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList

open Aeneas.Std katlang_kernel RustM3 parser Access.Root declarations

variable {p : Parser} {ks : List raw.Bundle} {xs : List Action}

private theorem open_error {reason n} :
    Stays (opens.Parser.open_error p reason n) p.tree p.stack := by
  unfold opens.Parser.open_error
  owns_walk []

private theorem ungrace {n} : Stays (opens.Parser.ungrace p n) p.tree p.stack := by
  unfold opens.Parser.ungrace
  owns_walk [open_error]

private theorem to_root : ∀ (p : Parser) path n,
    Stays (opens.Parser.normalize_open_loop0 p path n) p.tree p.stack := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Stays (loop p path n) p.tree p.stack)
  · frame_admissible
  intro loop ih p path n
  dsimp only
  owns_walk [ih,open_error]

private theorem from_root (path) : ∀ (p : Parser) n i,
    Stays (opens.Parser.normalize_open_loop1 p path n i) p.tree p.stack := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Stays (loop p n i) p.tree p.stack)
  · frame_admissible
  intro loop ih p n i
  dsimp only
  owns_walk [ih,ungrace]

private theorem normalize_open {n} : Stays (opens.Parser.normalize_open p n) p.tree p.stack := by
  unfold opens.Parser.normalize_open
  owns_walk [to_root,ungrace,from_root]

private theorem last_receiver (p : Parser) : ∀ i,
    Stays (opens.Parser.check_target_loop p i) p.tree p.stack := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays (loop i) p.tree p.stack)
  · frame_admissible
  intro loop ih i
  dsimp only
  owns_walk [ih]

private theorem check_target {text n} :
    Stays (opens.Parser.check_target p text n) p.tree p.stack := by
  unfold opens.Parser.check_target
  owns_walk [last_receiver,open_error]

/-- A text target becomes a finished call here. Any other target is still to come. -/
theorem open_target {o : opens.OpenList} (h : Held p.tree p.stack (o.items :: ks) xs)
    (below : Rests p.tree (.Body (.Target o)) xs) :
    Leaves ks (opens.Parser.open_target p o) := by
  unfold opens.Parser.open_target
  refine then_known (plan h rfl below) fun _ h => then_skip fun _ => ?_
  split
  · exact then_drop fun _ _ => then_text fun _ text => then_emit h (plain text) fun _ _ h =>
      then_bundle h fun _ _ h => then_tree h put fun _ h => then_emit h (plain rfl) fun _ _ h =>
        yield_node h.spend.1 h.spend.2.ready
  owns_walk []

/-- The scope is rescheduled first, so the list goes directly on top of it. -/
theorem begin_open {scope} (h : Held p.tree p.stack ks xs) (below : Based scope.body xs) :
    Leaves ks (opens.Parser.begin_open p scope) := by
  unfold opens.Parser.begin_open
  refine then_known (Q := fun q : Parser => Held q.tree q.stack ks xs) ?_ fun _ h =>
    then_skip fun _ => then_known (Q := fun q : Parser => Held q.tree q.stack ks xs) ?_
      fun _ h => then_known (plan h rfl below) fun _ h => ?_
  all_goals owns_walk []

private abbrev Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → katlang_kernel.parser.Stack → Option raw.Node → raw.Bundle → raw.Bundle →
    Result ParserRoom.Safe.Components) :=
  ∀ b dest i r t v c s o, Stays (f i r t v c s o b dest) t s

/-- The walk through one extracted copy of the rewriting loop. -/
local macro "copies" rule:ident : tactic => `(tactic| (
  intro b dest
  apply $rule:ident b dest (motive := fun loop => ∀ i r t v c s o, Stays (loop i r t v c s o) t s)
  · frame_admissible
  intro loop ih i r t v c s o
  dsimp only
  owns_walk [ih,normalize_open]))

private theorem copied :
    Copies opens.Parser.more_targets_loop0 ∧ Copies opens.Parser.more_targets_loop2 ∧
    Copies opens.Parser.more_targets_loop4 ∧ Copies opens.Parser.more_targets_loop6 ∧
    Copies opens.Parser.more_targets_loop9 ∧ Copies opens.Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · copies opens.Parser.more_targets_loop0.fixpoint_induct
  · copies opens.Parser.more_targets_loop2.fixpoint_induct
  · copies opens.Parser.more_targets_loop4.fixpoint_induct
  · copies opens.Parser.more_targets_loop6.fixpoint_induct
  · copies opens.Parser.more_targets_loop9.fixpoint_induct
  · copies opens.Parser.more_targets_loop11.fixpoint_induct

private abbrev Checks (f : Usize → Parser → Slice U16 → raw.Bundle →
    Result ParserRoom.Safe.Components) :=
  ∀ text dest j (p : Parser), Stays (f j p text dest) p.tree p.stack

/-- The walk through one extracted copy of the checking loop. -/
local macro "checks" rule:ident : tactic => `(tactic| (
  intro text dest
  apply $rule:ident text dest (motive := fun loop => ∀ j p, Stays (loop j p) p.tree p.stack)
  · frame_admissible
  intro loop ih j p
  dsimp only
  owns_walk [ih,check_target]))

private theorem checked :
    Checks opens.Parser.more_targets_loop1 ∧ Checks opens.Parser.more_targets_loop3 ∧
    Checks opens.Parser.more_targets_loop5 ∧ Checks opens.Parser.more_targets_loop7 ∧
    Checks opens.Parser.more_targets_loop10 ∧ Checks opens.Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · checks opens.Parser.more_targets_loop1.fixpoint_induct
  · checks opens.Parser.more_targets_loop3.fixpoint_induct
  · checks opens.Parser.more_targets_loop5.fixpoint_induct
  · checks opens.Parser.more_targets_loop7.fixpoint_induct
  · checks opens.Parser.more_targets_loop10.fixpoint_induct
  · checks opens.Parser.more_targets_loop12.fixpoint_induct

/-- The list waits for another target, or its bundle is no longer needed. -/
theorem more_targets {text} {o : opens.OpenList} (h : Held p.tree p.stack (o.items :: ks) xs)
    (below : Rests p.tree (.Body (.Target o)) xs) :
    Leaves ks (opens.Parser.more_targets p text o) := by
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked
  unfold opens.Parser.more_targets
  owns_walk [c0,c2,c4,c6,c9,c11,v1,v3,v5,v7,v10,v12]

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList
