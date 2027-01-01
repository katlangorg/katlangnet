import Proofs.M4.SourceSealingClosing

/-! The references of a body are listed, and the closing loop lists them for every body that selects
nothing. Both keep what the role walk keeps. -/

namespace RustM4.Configured.SourceSealing

open Aeneas Aeneas.Std Result katlang_kernel Access.Root Runs

variable {g : graph.Graph} {c d : signature.Selection} {y z : signature.System} {m u : budget.Meter}

/-- Recording a read changes the equations only. -/
private def Recorded (y z : signature.System) : Prop := z.uses = y.uses ∧ z.signatures = y.signatures

theorem edit_recorded {k : signature.Key} {e : signature.Equation} {back : signature.Equation → signature.System}
    (run : signature.System.edit y k = .ok (e,back)) :
    ∀ v, (back v).uses = y.uses ∧ (back v).signatures = y.signatures := by
  unfold signature.System.edit at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some x =>
    cases Result.ok_injective run
    exact fun _ => ⟨rfl,rfl⟩

private theorem record_recorded (y k n known) :
    Returns (fun x => Recorded y x.1) (signature.equations.System.record y k n known) := by
  have skip : ∀ {α : Type} {m : Result α} {k : α → Result (signature.System × scope.Index Unit)},
      (∀ x, Returns (fun x => Recorded y x.1) (k x)) → Returns (fun x => Recorded y x.1) (Aeneas.Std.bind m k) := by
    intro α m k next v run
    obtain ⟨x,_,last⟩ := returned run
    exact next x v last
  have edit : ∀ {k' : signature.Key}
      {next : signature.Equation × (signature.Equation → signature.System) → Result (signature.System × scope.Index Unit)},
      (∀ e back, (∀ v, Recorded y (back v)) → Returns (fun x => Recorded y x.1) (next (e,back))) →
      Returns (fun x => Recorded y x.1) (Aeneas.Std.bind (signature.System.edit y k') next) := by
    intro k' next h v run
    obtain ⟨⟨e,back⟩,ask,last⟩ := returned run
    exact h e back (edit_recorded ask) v last
  have done : ∀ {x : signature.System × scope.Index Unit}, Recorded y x.1 →
      Returns (fun x => Recorded y x.1) (.ok x) := by
    intro x h v run
    cases Result.ok_injective run
    exact h
  unfold signature.equations.System.record
  repeat' first
    | (apply edit; intro e back wrote)
    | (apply done; first | exact wrote _ | exact ⟨rfl,rfl⟩)
    | (apply skip; port_arg)
    | simp only [uncurry_apply_pair]
    | split

private theorem references_loop1_recorded (k) : ∀ it y known,
    Returns (Recorded y) (signature.equations.Selection.references_loop1 it y k known) := by
  apply signature.equations.Selection.references_loop1.fixpoint_induct k
    (motive := fun loop => ∀ it y known, Returns (Recorded y) (loop it y known))
  · frame_admissible
  · intro loop ih it y known v run
    obtain ⟨⟨o,it1⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,rfl⟩
    | some n =>
      obtain ⟨⟨y1,known1⟩,one,run⟩ := returned run
      have a := record_recorded _ _ _ _ _ one
      have b := ih _ _ _ v run
      exact ⟨b.1.trans a.1,b.2.trans a.2⟩

private theorem references_loop0_tells (g s f t i) : ∀ c m order n,
    Tells (Rewalked g) c (signature.equations.Selection.references_loop0 c g s f t i m order n) := by
  apply signature.equations.Selection.references_loop0.fixpoint_induct g s f t i
    (motive := fun loop => ∀ c m order n, Tells (Rewalked g) c (loop c m order n))
  · frame_admissible
  · intro loop ih c m order n
    dsimp only
    repeat' first | apply ih | apply walk_closed | (apply finished; exact .same rfl rfl rfl) | run_step

private theorem references_closed (c g s f t i m) :
    Tells (Rewalked g) c (signature.equations.Selection.references c g s f t i m) := by
  have listed : ∀ {c : signature.Selection} {β : Type} [Leaves β] {it k known} {next : signature.System → Result β},
      (∀ y, Recorded c.system y → Tells (Rewalked g) c (next y)) →
      Tells (Rewalked g) c (Aeneas.Std.bind (signature.equations.Selection.references_loop1 it c.system k known) next) := by
    intro c β _ it k known next h v run
    obtain ⟨y,go,last⟩ := returned run
    exact h y (references_loop1_recorded _ _ _ _ y go) v last
  unfold signature.equations.Selection.references
  repeat' first
    | apply references_loop0_tells
    | (apply listed; intro y kept)
    | (apply finished; first | exact .same rfl rfl rfl | exact .same kept.2 rfl kept.1)
    | run_step

private theorem close_loop_tells (g s f t) : ∀ c m i,
    Tells (Rewalked g) c (signature.equations.Selection.close_loop c g s f t m i) := by
  apply signature.equations.Selection.close_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ c m i, Tells (Rewalked g) c (loop c m i))
  · frame_admissible
  · intro loop ih c m i
    dsimp only
    repeat' first | apply ih | apply references_closed | (apply finished; exact .same rfl rfl rfl) | run_step

theorem close_closed {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
    (run : signature.equations.Selection.close c g s f t m = .ok (d,u)) : Rewalked g c d := by
  unfold signature.equations.Selection.close at run
  obtain ⟨x,go,last⟩ := returned run
  cases Result.ok_injective last
  exact close_loop_tells _ _ _ _ _ _ _ x go

/-- Closing leaves stored markers and demands. -/
theorem source_closed_uses {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
    (run : signature.equations.Selection.close c g s f t m = .ok (d,u))
    (neat : ∀ x ∈ c.system.uses.val, Neat g x) : ∀ x ∈ d.system.uses.val, Neat g x :=
  (close_closed run).neat neat

private theorem survey_loop_tells (g s f t) : ∀ it c m,
    Tells (Rewalked g) c (signature.equations.Selection.survey_loop it c g s f t m) := by
  apply signature.equations.Selection.survey_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ it c m, Tells (Rewalked g) c (loop it c m))
  · frame_admissible
  · intro loop ih it c m
    dsimp only
    repeat' first | apply ih | apply references_closed | (apply finished; exact .same rfl rfl rfl) | run_step

theorem survey_closed (c g s f t keys m) :
    Tells (Rewalked g) c (signature.equations.Selection.survey c g s f t keys m) := by
  unfold signature.equations.Selection.survey
  repeat' first | apply survey_loop_tells | run_step

end RustM4.Configured.SourceSealing
