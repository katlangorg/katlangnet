import Proofs.M4.SourceScheduledReadingsStarts
import Proofs.M4.Ancestry

/-! The refusals of one read. Each call here answers, and a refusal names a
stored expression as its read. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open exposure.checks (Denied)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {m c : Nat} {id site : graph.Instance} {n : graph.Node}
  {t : scope.Index graph.Node} {w : walk.Pending graph.Node}

/-- Every body of the program climbs through the derived levels. -/
def Ranked (g : graph.Graph) (a : exposure.Exposure) : Prop :=
  ∀ i : graph.Instance, i.val < g.bodies.val.length → ∃ xs, Access.Valid a.levels (some i) xs

/-- A refusal of a stored read. -/
def Reported (g : graph.Graph) (o : Option Denied) : Prop := ∀ d, o = some d → Stored g d.read

theorem reported_none (g : graph.Graph) : Reported g none := fun _ no => by cases no

theorem reported_some {d : Denied} (low : Stored g d.read) : Reported g (some d) := fun _ same => by
  cases same
  exact low

private theorem impossible_loop (tree : Ranked g a) (at_ : site.val < g.bodies.val.length) :
    ∀ (xs : List exposure.Requirement) it, Rest it xs →
      exposure.checks.Exposure.impossible_loop it a.complete a.members a.provisional a.rows
        a.levels a.solved site ⦃ _ => True ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it rest
    rw [exposure.checks.Exposure.impossible_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl trivial
  | cons r xs ih =>
    intro it rest
    obtain ⟨jt,get,later⟩ := more rest
    obtain ⟨_,chain⟩ := tree site at_
    obtain ⟨k,read,_⟩ := Access.depth chain r.owner
    rw [exposure.checks.Exposure.impossible_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    unfold exposure.Exposure.reachable
    dsimp only
    rw [read,bind_ok,bind_ok]
    split
    · exact ih jt later
    · exact returns rfl trivial

private theorem impossible_runs (tree : Ranked g a) (at_ : site.val < g.bodies.val.length)
    (m : graph.Member) : exposure.checks.Exposure.impossible a site m ⦃ _ => True ⦄ := by
  unfold exposure.checks.Exposure.impossible
  dsimp only
  go get_runs _ _ as o _
  cases o with
  | none => exact returns rfl trivial
  | some v =>
    dsimp only
    go iter_runs v as it rest
    exact impossible_loop tree at_ v.val it rest

theorem denial_runs (h : View p g s f) (tree : Ranked g a) (at_ : site.val < g.bodies.val.length)
    {m : graph.Member} (low : m.val < p.members.val.length) (ok : Stored g n)
    (receiver : graph.Node) (opening : Bool) :
    exposure.checks.Exposure.denial a g site m n receiver opening ⦃ o => Reported g o ⦄ := by
  unfold exposure.checks.Exposure.denial
  go impossible_runs tree at_ m as o _
  cases o with
  | none => exact returns rfl (reported_none g)
  | some r =>
    dsimp only
    go h.property low as q _
    exact returns rfl (reported_some ok)

theorem branch_runs (read receiver : graph.Node) (w : graph.Name) (ok : Stored g read) :
    exposure.checks.branch_only read receiver w ⦃ d => Stored g d.read ⦄ := by
  unfold exposure.checks.branch_only
  exact returns rfl ok

theorem provided_runs (h : Mapped p g s f map) (tree : Ranked g a) (table : Aligned t)
    (at_ : site.val < g.bodies.val.length) (ok : Stored g n) :
    exposure.checks.Exposure.provided a g ⟨s,f,map⟩ t site n ⦃ o => Reported g o ⦄ := by
  unfold exposure.checks.Exposure.provided
  go level_runs h.ground (h.count ▸ at_) as l _
  split
  · go h.selection_runs ok as r inside
    cases r
    case Opened level m =>
      dsimp only
      go h.property inside as q _
      go index_runs table level q.owner as o _
      cases o with
      | none => exact returns rfl (reported_none g)
      | some receiver => exact denial_runs h.toView tree at_ inside ok receiver false
    all_goals exact returns rfl (reported_none g)
  · exact returns rfl (reported_none g)

private theorem steps_loop (h : Mapped p g s f map) (tree : Ranked g a)
    (at_ : site.val < g.bodies.val.length) : ∀ c (w : walk.Pending graph.Node),
      Pile (Stored g) m c w →
        exposure.checks.Exposure.steps_loop w a g map site ⦃ o _ => Reported g o ⦄ := by
  intro c
  induction c with
  | zero =>
    intro w pile
    rw [exposure.checks.Exposure.steps_loop.eq_def]
    go pile.pop_runs as ⟨o,z⟩ ⟨_,each⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl (reported_none g)
    | some n =>
      obtain ⟨_,d,bad,_⟩ := each n rfl
      omega
  | succ c ih =>
    intro w pile
    rw [exposure.checks.Exposure.steps_loop.eq_def]
    go pile.pop_runs as ⟨o,z⟩ ⟨_,each⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl (reported_none g)
    | some n =>
      obtain ⟨low,d,same,rest⟩ := each n rfl
      obtain rfl : c = d := by omega
      dsimp only
      go stored_runs low as e read
      cases eq : e.term
      case Dot receiver member o args k =>
        dsimp only
        go h.at_runs low as q placed
        cases route : q.route
        case Declared m1 =>
          dsimp only
          go denial_runs h.toView tree at_ (h.routes q (List.mem_of_getElem? placed) m1 route) low
            receiver false as o1 ok
          cases o1 with
          | none => exact ih z rest
          | some d => exact returns rfl ok
        case BranchOnly x =>
          dsimp only
          go branch_runs n receiver member low as d ok
          exact returns rfl (reported_some ok)
        all_goals exact returns rfl (reported_none g)
      all_goals exact returns rfl (reported_none g)

theorem steps_runs (h : Mapped p g s f map) (tree : Ranked g a)
    (at_ : site.val < g.bodies.val.length) (pile : Pile (Stored g) m c w) :
    exposure.checks.Exposure.steps a g ⟨s,f,map⟩ site w ⦃ o _ => Reported g o ⦄ :=
  steps_loop h tree at_ c w pile

private theorem edges_loop (fit : g.nodes.val.length + 1 ≤ Usize.max) : ∀ k (n : graph.Node) c
    (w : walk.Pending graph.Node), Drop g k n → Pile (Stored g) (g.nodes.val.length + 1) c w →
      c + k ≤ g.nodes.val.length + 1 →
        exposure.checks.edges_loop g w n
          ⦃ z => ∃ d, Pile (Stored g) (g.nodes.val.length + 1) d z ⦄ := by
  intro k
  induction k with
  | zero =>
    intro n c w drop pile _
    cases drop with
    | @stop _ b read last =>
      rw [exposure.checks.edges_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok]
      cases eq : b.term
      case Dot m q z o r =>
        cases o with
        | some _ => exact returns rfl ⟨c,pile⟩
        | none => exact (last m q z r eq).elim
      all_goals exact returns rfl ⟨c,pile⟩
  | succ k ih =>
    intro n c w drop pile room
    have low := drop.low
    cases drop with
    | @step _ _ m b q z r read dot rest =>
      rw [exposure.checks.edges_loop.eq_def,(Admit.expr_iff ..).mpr read,bind_ok,dot]
      dsimp only
      go pile.push_runs (y := n) low (by omega) fit as u next
      exact ih m (c+1) u rest next (by omega)

/-- The plain receivers of a read, with the read itself. -/
theorem edges_runs (fit : g.nodes.val.length + 1 ≤ Usize.max) {outer : graph.Node}
    (low : Stored g outer) (fin : Finite g n) :
    exposure.checks.edges g outer n
      ⦃ z => ∃ d, Pile (Stored g) (g.nodes.val.length + 1) d z ⦄ := by
  obtain ⟨k,drop⟩ := drops fin
  unfold exposure.checks.edges
  go pile_new (Stored g) (g.nodes.val.length + 1) as w none
  go none.push_runs (y := outer) low (by omega) fit as u one
  exact edges_loop fit k n 1 u drop one (by have := drop.short; omega)

theorem before_runs (s : scope.Scopes) (i : graph.Instance) :
    scope.Scopes.before s i ⦃ _ => True ⦄ := by
  have one : scope.Scopes.entered s i ⦃ _ => True ⦄ := by
    unfold scope.Scopes.entered
    dsimp only
    go get_runs _ _ as o _
    quick
  have two : scope.Scopes.current s i ⦃ _ => True ⦄ := by
    unfold scope.Scopes.current
    dsimp only
    go get_runs _ _ as o _
    quick
  unfold scope.Scopes.before
  go one as b _
  split
  · go two as b1 _
    quick
  · quick

end RustM4.Configured.SourceScheduledReadings
