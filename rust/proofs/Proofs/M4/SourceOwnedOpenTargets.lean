import Proofs.M4.BodyState
import Proofs.M4.SourceOwnedOpenEdits

/-! The temporary list of an `open` moves between its two frames until the
last target is read. Then its rows are copied into the scope and the list
itself is given up. A quoted target gets a separate list for its call. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen

open Aeneas.Std katlang_kernel RustM3 parser Access.Root declarations

variable {p : Parser} {o : opens.OpenList} {ds : List raw.Body} {gs : List raw.Bundle}

/-! ## Corrected paths -/

private theorem open_error {reason n} :
    Stays ds gs [] (opens.Parser.open_error p reason n) p.tree p.stack := by
  unfold opens.Parser.open_error
  owned_walk []

private theorem ungrace {n} :
    Stays ds gs [] (opens.Parser.ungrace p n) p.tree p.stack := by
  unfold opens.Parser.ungrace
  owned_walk [open_error]

private theorem to_root : ∀ (p : Parser) path n,
    Stays ds gs [] (opens.Parser.normalize_open_loop0 p path n) p.tree p.stack := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Stays ds gs [] (loop p path n) p.tree p.stack)
  · frame_admissible
  intro loop ih p path n
  dsimp only
  owned_walk [ih,open_error]

/-- A corrected member is stored without arguments, so it takes no list. -/
private theorem from_root (path) : ∀ (p : Parser) n i,
    Stays ds gs [] (opens.Parser.normalize_open_loop1 p path n i) p.tree p.stack := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Stays ds gs [] (loop p n i) p.tree p.stack)
  · frame_admissible
  intro loop ih p n i
  dsimp only
  owned_walk [ih,ungrace]

private theorem normalize_open {n} :
    Stays ds gs [] (opens.Parser.normalize_open p n) p.tree p.stack := by
  unfold opens.Parser.normalize_open
  owned_walk [to_root,ungrace,from_root]

private theorem last_receiver (p : Parser) : ∀ i,
    Stays ds gs [] (opens.Parser.check_target_loop p i) p.tree p.stack := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Stays ds gs [] (loop i) p.tree p.stack)
  · frame_admissible
  intro loop ih i
  dsimp only
  owned_walk [ih]

private theorem check_target {text n} :
    Stays ds gs [] (opens.Parser.check_target p text n) p.tree p.stack := by
  unfold opens.Parser.check_target
  owned_walk [last_receiver,open_error]

/-! ## Targets -/

/-- The scope continues below the first target, on every recovery path too. -/
theorem begin_open {scope : ScopeState} (own : scope.body ∈ ds) :
    Stays ds gs [] (opens.Parser.begin_open p scope) p.tree p.stack := by
  unfold opens.Parser.begin_open
  owned_walk []

theorem open_target (own : o.scope.body ∈ ds) :
    Stays ds gs [o.items] (opens.Parser.open_target p o) p.tree p.stack := by
  unfold opens.Parser.open_target
  owned_walk [then_text,yield_node]

private abbrev Copies (ds : List raw.Body) (gs : List raw.Bundle)
    (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
      Declarations → katlang_kernel.parser.Stack → Option raw.Node → raw.Bundle → raw.Bundle →
      Result ParserRoom.Safe.Components) :=
  ∀ b dest i r t v c s o, Stays ds gs [] (f i r t v c s o b dest) t s

/-- The walk through one extracted copy of the rewriting loop. -/
local macro "copies" rule:ident : tactic => `(tactic| (
  intro b dest
  apply $rule:ident b dest
    (motive := fun loop => ∀ i r t v c s o, Stays ds gs [] (loop i r t v c s o) t s)
  · frame_admissible
  intro loop ih i r t v c s o
  dsimp only
  owned_walk [ih,normalize_open]))

private theorem copied :
    Copies ds gs opens.Parser.more_targets_loop0 ∧ Copies ds gs opens.Parser.more_targets_loop2 ∧
    Copies ds gs opens.Parser.more_targets_loop4 ∧ Copies ds gs opens.Parser.more_targets_loop6 ∧
    Copies ds gs opens.Parser.more_targets_loop9 ∧
    Copies ds gs opens.Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · copies opens.Parser.more_targets_loop0.fixpoint_induct
  · copies opens.Parser.more_targets_loop2.fixpoint_induct
  · copies opens.Parser.more_targets_loop4.fixpoint_induct
  · copies opens.Parser.more_targets_loop6.fixpoint_induct
  · copies opens.Parser.more_targets_loop9.fixpoint_induct
  · copies opens.Parser.more_targets_loop11.fixpoint_induct

private abbrev Checks (ds : List raw.Body) (gs : List raw.Bundle)
    (f : Usize → Parser → Slice U16 → raw.Bundle → Result ParserRoom.Safe.Components) :=
  ∀ text dest j (p : Parser), Stays ds gs [] (f j p text dest) p.tree p.stack

/-- The walk through one extracted copy of the checking loop. -/
local macro "checks" rule:ident : tactic => `(tactic| (
  intro text dest
  apply $rule:ident text dest
    (motive := fun loop => ∀ j p, Stays ds gs [] (loop j p) p.tree p.stack)
  · frame_admissible
  intro loop ih j p
  dsimp only
  owned_walk [ih,check_target]))

private theorem checked :
    Checks ds gs opens.Parser.more_targets_loop1 ∧ Checks ds gs opens.Parser.more_targets_loop3 ∧
    Checks ds gs opens.Parser.more_targets_loop5 ∧ Checks ds gs opens.Parser.more_targets_loop7 ∧
    Checks ds gs opens.Parser.more_targets_loop10 ∧
    Checks ds gs opens.Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · checks opens.Parser.more_targets_loop1.fixpoint_induct
  · checks opens.Parser.more_targets_loop3.fixpoint_induct
  · checks opens.Parser.more_targets_loop5.fixpoint_induct
  · checks opens.Parser.more_targets_loop7.fixpoint_induct
  · checks opens.Parser.more_targets_loop10.fixpoint_induct
  · checks opens.Parser.more_targets_loop12.fixpoint_induct

/-- After a comma the same list waits for one more target. Every other way
out copies its rows and gives it up. -/
theorem more_targets {text} (own : o.scope.body ∈ ds) :
    Stays ds gs [o.items] (opens.Parser.more_targets p text o) p.tree p.stack := by
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied (ds := ds) (gs := gs)
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked (ds := ds) (gs := gs)
  unfold opens.Parser.more_targets
  owned_walk [c0,c2,c4,c6,c9,c11,v1,v3,v5,v7,v10,v12]

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen
