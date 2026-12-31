import Proofs.M4.SourceChoosingClock

/-! Whether a closed list can supply a callee. The question walks the
callee's stored list and looks every name up once. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {r : signature.roles.References} {R : graph.Node → Prop} {c : signature.Selection}

theorem cursor_runs (q : Lists g) {ps : graph.Patterns} (low : ps.val < g.patterns.val.length) :
    walk.PatternWalk.start ps ⦃ c => ∃ xs, Patterns.Ready g c xs ⦄ := by
  obtain ⟨v,read⟩ : ∃ v, g.patterns.val[ps.val]? = some v := ⟨_,List.getElem?_eq_getElem low⟩
  obtain ⟨xs,all⟩ := q v (List.mem_of_getElem? read)
  obtain ⟨c,run,ready⟩ := Patterns.start read all
  exact returns run ⟨xs,ready⟩

theorem select_low (w : World g s f t R) {i : graph.Instance} (low : i.val < g.bodies.val.length)
    (n : graph.Name) : scope.Scopes.select s i n .Lexical ⦃ _o => True ⦄ := by
  obtain ⟨o,run⟩ := w.visible i n low
  exact returns run trivial

private theorem supplies_loop (w : World g s f t R) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) : ∀ (ps : List graph.Pattern) (d : walk.PatternWalk) m,
      Patterns.Ready g d ps → scope.Scopes.supplies_loop g s i m d ⦃ _b u => Later m u ⦄ := by
  intro ps
  induction ps with
  | nil =>
    intro d m ready
    obtain ⟨_,next,_⟩ := Patterns.advance ready
    rw [scope.Scopes.supplies_loop.eq_def,next,bind_ok]
    exact returns rfl (.refl m)
  | cons p ps ih =>
    intro d m ready
    obtain ⟨e,next,rest⟩ := Patterns.advance ready
    rw [scope.Scopes.supplies_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair,List.head?_cons]
    cases p.kind
    case Bind b =>
      dsimp only
      step with read_runs as ⟨paid,u,later,_⟩
      split
      · step with select_low w low as ⟨o⟩
        cases o with
        | none => branches; exact returns rfl later
        | some x =>
          cases x <;> dsimp only <;> rw [bind_ok,bind_ok]
          · simp only [uncurry_apply_pair,ite_eq_left]
            step with ih e u rest as ⟨_,v,more⟩
            exact later.trans more
          · simp only [uncurry_apply_pair,Bool.false_eq_true,ite_false]
            exact returns rfl later
      · exact returns rfl later
    all_goals exact ih e m rest

theorem supplies_runs (w : World g s f t R) (q : Lists g) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) {ps : graph.Patterns} (stored : ps.val < g.patterns.val.length)
    (m : budget.Meter) : scope.Scopes.supplies s g i ps m ⦃ _b u => Later m u ⦄ := by
  obtain ⟨d,start,xs,ready⟩ := finishes (cursor_runs q stored)
  unfold scope.Scopes.supplies
  rw [start,bind_ok]
  exact supplies_loop w low xs d m ready

theorem asked_runs (h : Good g c) (i ps : Usize) : scope.Index.get c.gates i ps ⦃ _o => True ⦄ := by
  obtain ⟨o,run,_⟩ := indexed h.gates i ps
  exact returns run trivial

theorem noted_runs (h : Good g c) (i ps : Usize) (b : Bool)
    (room : c.gates.entries.val.length < Usize.max) :
    scope.Index.insert c.gates i ps b ⦃ _new u => Good g {c with gates := u} ∧
      u.entries.val.length ≤ c.gates.entries.val.length + 1 ⦄ := by
  obtain ⟨fresh,u,run,ok,_,change⟩ := Ownership.insert h.gates i ps b room
  refine returns run ⟨⟨h.system,h.answers,ok⟩,?_⟩
  cases fresh
  · have same : u = c.gates := change
    rw [same]; omega
  · have grown := change.1
    rw [grown]; simp

attribute [scoped step] cursor_runs select_low supplies_runs asked_runs noted_runs

theorem blocks_runs (w : World g r.scopes r.facts r.map R) (q : Lists g) (h : Good g c)
    {n : graph.Node} (kept : Kept g r.map R n) (room : c.gates.entries.val.length < Usize.max)
    (m : budget.Meter) :
    signature.roles.Selection.blocks c g r n m ⦃ _b d u => Good g d ∧ Kin c d ∧ Later m u ∧
      d.gates.entries.val.length ≤ c.gates.entries.val.length + 1 ⦄ := by
  have here := kept.1
  have same := Kin.refl c
  have later := Later.refl m
  unfold signature.roles.Selection.blocks
  step*
  exact ⟨‹_›,rfl,‹_›,‹_›⟩

end RustM4.Configured.SourceChoosing
