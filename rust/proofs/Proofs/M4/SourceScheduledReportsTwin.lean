import Proofs.M4.SourceScheduledReportsInner

/-! The completion walk of the rewritten program takes the steps that it
takes before the rewrite, and meets the same expressions. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledSettlement (returns finishes via Ground)
open Access.Placement (retained Stable)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h p : graph.Graph} {s : scope.Scopes} {t u : overlay.Map}

/-- Two programs and places that agree on all that the walk of the first
one reads. -/
structure Twin (h p : graph.Graph) (s : scope.Scopes) (t u : overlay.Map) : Prop where
  nodes : h.nodes.val <+: p.nodes.val
  rows : h.rows.val <+: p.rows.val
  links : h.links.val <+: p.links.val
  declared : ∀ i : graph.Instance, scope.declared p i = scope.declared h i
  opened : ∀ i : graph.Instance, scope.Scopes.opened s p i = scope.Scopes.opened s h i
  places : ∀ (i : Nat) (x : overlay.Place), t.places.val[i]? = some x →
    ∃ y : overlay.Place, u.places.val[i]? = some y ∧ y.detected = x.detected

theorem Twin.of (one : Stable g h) (two : Stable g p) (nodes : g.nodes.val <+: h.nodes.val)
    (nodes' : h.nodes.val <+: p.nodes.val) (rows : h.rows.val <+: p.rows.val)
    (links : h.links.val <+: p.links.val)
    (low : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, n.val < g.nodes.val.length)
    (places : ∀ (i : Nat) (x : overlay.Place), t.places.val[i]? = some x →
      ∃ y : overlay.Place, u.places.val[i]? = some y ∧ y.detected = x.detected) :
    Twin h p s t u :=
  ⟨nodes',rows,links,fun i => (declared_same two i).trans (declared_same one i).symm,
    fun i => (opened_same (nodes.trans nodes') low i).trans (opened_same nodes low i).symm,places⟩

variable {R : graph.Node → Prop} {D : graph.Instance → Nat} {T : Nat}

theorem Twin.expr (w : Twin h p s t u) {n : graph.Node} {e} (read : h.nodes.val[n.val]? = some e) :
    graph.Graph.expr p n = graph.Graph.expr h n :=
  ((Admit.expr_iff ..).mpr (ahead w.nodes read)).trans ((Admit.expr_iff ..).mpr read).symm

theorem Twin.items (w : Twin h p s t u) {r : graph.Rows} {v} (read : h.rows.val[r.val]? = some v) :
    graph.Graph.bundle_items p r = graph.Graph.bundle_items h r := by
  simp only [graph.Graph.bundle_items,deref_val,fetch,read,ahead w.rows read]

private theorem Twin.child (w : Twin h p s t u) {term : graph.Term} {es : List Address}
    (parts : children h term = some es) (i : Usize) : walk.child p term i = walk.child h term i := by
  have list {r : graph.Rows} {v} (read : h.rows.val[r.val]? = some v) (j pos) :
      walk.at p r j pos = walk.at h r j pos := by
    unfold walk.at
    rw [w.items read]
  cases term with
  | Capture r | List r =>
    obtain ⟨v,read,_⟩ := Option.map_eq_some_iff.mp parts
    simp only [walk.child,list read]
  | Call n r | Select n r =>
    obtain ⟨v,read,_⟩ := Option.map_eq_some_iff.mp parts
    simp only [walk.child,list read]
  | Dot a b c args d =>
    cases args with
    | none => simp only [walk.child]
    | some r =>
      obtain ⟨v,read,_⟩ := Option.map_eq_some_iff.mp parts
      simp only [walk.child,list read]
  | Comparison n k =>
    obtain ⟨v,read,_⟩ := Option.map_eq_some_iff.mp parts
    simp only [walk.child,deref_val,fetch,read,ahead w.links read]
  | _ => simp only [walk.child]

/-- One step of the walk reads the same in both programs. -/
private theorem advance_same (w : Twin h p s t u) {k : completion.Completion} {x : completion.Step}
    {rest : List completion.Step} {b : Nat} (jobs : SourceChoosing.Jobs h s t R b (x :: rest)) :
    completion.Completion.advance k p s u x = completion.Completion.advance k h s t x := by
  unfold completion.Completion.advance
  cases jobs with
  | body low more =>
    dsimp only
    unfold completion.Completion.schedule
    rw [w.declared,w.opened]
  | @rows i j late v c _ _ low level trees more =>
    dsimp only
    unfold completion.Completion.row
    rw [(SourceScheduledTables.level_iff _).mpr level]
    simp only [bind_ok,deref_val,fetch]
    cases read : v.written.val[j.val]? with
    | none => simp only
    | some row =>
      obtain ⟨q,place,_⟩ := trees row (List.mem_of_getElem? read)
      obtain ⟨y,other,same⟩ := w.places _ _ place
      simp only [overlay.Map.at,deref_val,fetch,place,other,bind_ok,same]
  | visit low tree cost more =>
    obtain ⟨e,read,_⟩ := tree.known
    dsimp only
    unfold completion.Completion.visit
    rw [w.expr read]
  | slots low read trees more =>
    dsimp only
    rw [w.items read]
  | arguments low read trees cost more =>
    dsimp only
    rw [w.items read]
  | children low read parts small trees more =>
    dsimp only
    rw [w.expr read,(Admit.expr_iff ..).mpr read,bind_ok,bind_ok,w.child parts]
  | report told other more => rfl

/-- The walk of the rewritten program reaches the same next event. -/
theorem Twin.next (w : Twin h p s t u) (f : SourceChoosing.Furnished h s t R D T)
    (big : T < Usize.max) : ∀ (q : Nat) (k : completion.Completion) (xs : List graph.Instance),
      SourceChoosing.Tour h s t R D T k xs q → q < Usize.max →
        completion.Completion.next k p s u = completion.Completion.next k h s t := by
  unfold completion.Completion.next
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k xs tour room
    obtain ⟨todo,b,stack,jobs,left⟩ := tour.work
    rw [completion.Completion.next_loop.eq_def k p,completion.Completion.next_loop.eq_def k h]
    cases todo with
    | nil =>
      rw [stack.nil,bind_ok,bind_ok]
      simp only [uncurry_apply_pair]
    | cons x rest =>
      obtain ⟨v,run,pile⟩ := stack.pop
      rw [run,bind_ok,bind_ok]
      simp only [uncurry_apply_pair]
      rw [advance_same w jobs]
      obtain ⟨⟨o,z⟩,go,goes⟩ := finishes (SourceChoosing.advance_runs f big (k := {k with work := v})
        tour.met tour.low pile jobs left room)
      rw [go,bind_ok,bind_ok]
      simp only [uncurry_apply_pair]
      cases o with
      | some e => simp only [core.option.Option.is_some,Option.isSome_some,↓reduceIte]
      | none =>
        obtain ⟨_,ys,r,after,less,_⟩ := goes
        simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
        exact ih r less z ys after (by omega)

end RustM4.Configured.SourceScheduledReports
