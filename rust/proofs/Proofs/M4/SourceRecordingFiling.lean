import Proofs.M4.SourceScheduledReportsTraced

/-! The reports of the selection and of the rewrite file an import only
through its unit and walk. This holds for every finished run. -/

namespace RustM4.Configured.SourceRecording

open Aeneas.Std katlang_kernel Access.Root SourceScheduledReports

variable {α β : Type} {g : graph.Graph} {s t : reports.Reports}

private class Sink (α : Type) where
  bag : α → reports.Reports

private instance : Sink reports.Reports := ⟨fun r => r⟩
private instance {β : Type} : Sink (reports.Reports × β) := ⟨fun p => p.1⟩

private abbrev Keeps (g : graph.Graph) (s : reports.Reports) {α} [Sink α] (m : Result α) :=
  Returns (fun p => Filed (units g) s.imports → Filed (units g) (Sink.bag p).imports) m

private theorem skip [Sink β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Keeps g s (k a)) : Keeps g s (Aeneas.Std.bind m k) := by
  intro b get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a b step

private theorem chain [Sink α] [Sink β] {m : Result α} {k : α → Result β}
    (first : Keeps g s m) (tail : ∀ a, Keeps g (Sink.bag a) (k a)) :
    Keeps g s (Aeneas.Std.bind m k) := by
  intro b get
  obtain ⟨a,call,step⟩ := returned get
  exact fun ok => tail a b step (first a call ok)

private theorem done [Sink α] (a : α) (same : (Sink.bag a).imports = s.imports) :
    Keeps g s (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact fun ok => same ▸ ok

private theorem problem (s : reports.Reports) (p : reports.Phase) (loc : Option graph.Site)
    (why : reports.Reason) : Keeps g s (reports.Reports.error s p loc why) := by
  intro t call ok
  obtain ⟨u,run,same⟩ := SourceScheduledSettlement.finishes (noted s p loc why)
  cases Result.ok_injective (run.symm.trans call)
  exact same ▸ ok

private theorem imported (room : 4 * (units g).length < Usize.max) (s : reports.Reports)
    (p : reports.Phase) (x : scope.Inner) : Keeps g s (reports.Reports.import s p g x) := by
  intro t call ok
  have low : x.body.val < g.bodies.val.length := by
    rw [reports.Reports.import] at call
    obtain ⟨_,read,_⟩ := returned call
    exact (List.getElem?_eq_some_iff.mp ((Admit.body_iff ..).mp read)).choose
  obtain ⟨u,run,more⟩ := SourceScheduledSettlement.finishes (import_runs p low ok room)
  cases Result.ok_injective (run.symm.trans call)
  exact more

local macro "file_step" : tactic => `(tactic|
  first
  | ((with_reducible_and_instances apply done); rfl)
  | with_reducible_and_instances apply problem
  | (with_reducible_and_instances apply chain; rotate_left; port_arg)
  | (with_reducible_and_instances apply skip; port_arg)
  | split
  | simp only [RustM4.Reporting.Pass.pair,Function.uncurry])

private theorem rejectedLoop (phase p c i) : ∀ it self,
    Keeps g self (reports.Reports.rejected_loop1 it self phase g p c i) := by
  apply reports.Reports.rejected_loop1.fixpoint_induct phase g p c i
    (motive := fun loop => ∀ it self, Keeps g self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first
    | apply ih
    | exact (problem _ _ _ _ : Keeps g { self with refused := true } _)
    | file_step

private theorem rejected (self phase p c i keys) :
    Keeps g self (reports.Reports.rejected self phase g p c i keys) := by
  unfold reports.Reports.rejected
  repeat' first | with_reducible_and_instances apply rejectedLoop | file_step

private theorem refusalsLoop (phase p c last) : ∀ self i,
    Keeps g self (reports.Reports.refusals_loop self phase g p c last i) := by
  apply reports.Reports.refusals_loop.fixpoint_induct phase g p c last
    (motive := fun loop => ∀ self i, Keeps g self (loop self i))
  · frame_admissible
  intro loop ih self i
  dsimp only
  repeat' first | apply ih | with_reducible_and_instances apply rejected | file_step

private theorem refusals (self phase p c unit) :
    Keeps g self (reports.Reports.refusals self phase g p c unit) := by
  unfold reports.Reports.refusals
  repeat' first | with_reducible_and_instances apply refusalsLoop | file_step

private theorem selectionLoop (room : 4 * (units g).length < Usize.max)
    (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) : ∀ it self,
    Keeps g self (reports.Reports.selection_loop it self g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply reports.Reports.selection_loop.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ it self, Keeps g self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | with_reducible_and_instances apply imported room | file_step

/-- Whatever the selection reports, the table of imports stays short. -/
theorem selection_files {p c} (room : 4 * (units g).length < Usize.max)
    (ok : Filed (units g) t.imports) {e : reports.Reports}
    (run : reports.Reports.selection t g p c = .ok e) : Filed (units g) e.imports := by
  have all : Keeps g t (reports.Reports.selection t g p c) := by
    unfold reports.Reports.selection
    repeat' first
      | with_reducible_and_instances apply selectionLoop room
      | with_reducible_and_instances apply refusals
      | file_step
  exact all e run ok

private theorem shape (self c id) :
    Keeps g self (reports.formation.Reports.signature_shape self g c id) := by
  unfold reports.formation.Reports.signature_shape
  repeat' file_step

private theorem clause (self p c id) :
    Keeps g self (reports.formation.Reports.clause self g p c id) := by
  unfold reports.formation.Reports.clause
  repeat' first | with_reducible_and_instances apply refusals | file_step

private theorem marked (self c p id) :
    Keeps g self (reports.formation.Reports.marked self g c p id) := by
  unfold reports.formation.Reports.marked
  repeat' file_step

private theorem slot (self : reports.Reports) (v : reports.formation.Formation) (n) :
    Keeps g self (reports.formation.Reports.slot self v n) := by
  unfold reports.formation.Reports.slot
  repeat' file_step

private theorem forwardsLoop (v b o v1 v2 i i1 t c v3 p site j i2 i3) : ∀ self left i4,
    Keeps g self (reports.formation.Reports.forwards_loop self v b o v1 v2 i i1 t c v3 p site j
      i2 i3 left i4) := by
  apply reports.formation.Reports.forwards_loop.fixpoint_induct v b o v1 v2 i i1 t c v3 p site j
    i2 i3 (motive := fun loop => ∀ self left i4, Keeps g self (loop self left i4))
  · frame_admissible
  intro loop ih self left i4
  dsimp only
  repeat' first | apply ih | file_step

private theorem forwards (self : reports.Reports) (r p site j) :
    Keeps g self (reports.formation.Reports.forwards self r p site j) := by
  unfold reports.formation.Reports.forwards
  repeat' first | with_reducible_and_instances apply forwardsLoop | file_step

private theorem lifting (self : reports.Reports) (v n) :
    Keeps g self (reports.formation.Reports.lifting self v n) := by
  unfold reports.formation.Reports.lifting
  repeat' first | with_reducible_and_instances apply forwards | file_step

private theorem handle (room : 4 * (units g).length < Usize.max)
    (v : reports.formation.Formation) (same : v.arena = g) (event self) :
    Keeps g self (reports.formation.Formation.handle v event self) := by
  subst same
  unfold reports.formation.Formation.handle
  repeat' first
    | with_reducible_and_instances apply imported room
    | with_reducible_and_instances apply clause
    | with_reducible_and_instances apply shape
    | with_reducible_and_instances apply lifting
    | with_reducible_and_instances apply slot
    | with_reducible_and_instances apply marked
    | file_step

set_option maxHeartbeats 1600000 in
private theorem rewriteLoop (room : 4 * (units g).length < Usize.max)
    (u c p v b o v1 v2 i i1 t d v3 f first) : ∀ self progress walk,
    Keeps g self (reports.formation.Reports.rewrite_loop1 u self g c p v b o v1 v2 i i1 t d v3 f
      first progress walk) := by
  apply reports.formation.Reports.rewrite_loop1.fixpoint_induct u g c p v b o v1 v2 i i1 t d v3 f
    first (motive := fun loop => ∀ self progress walk, Keeps g self (loop self progress walk))
  · frame_admissible
  intro loop ih self progress walk
  dsimp only
  repeat' first
    | apply ih
    | with_reducible_and_instances apply imported room
    | ((with_reducible_and_instances apply handle room); rfl)
    | file_step

/-- Whatever the rewrite reports, the table of imports stays short. -/
theorem rewrite_files {c p r f u} (room : 4 * (units g).length < Usize.max)
    (ok : Filed (units g) t.imports) {e : reports.Reports}
    (run : reports.formation.Reports.rewrite t g c p r f u = .ok e) : Filed (units g) e.imports := by
  have all : Keeps g t (reports.formation.Reports.rewrite t g c p r f u) := by
    unfold reports.formation.Reports.rewrite
    repeat' first | with_reducible_and_instances apply rewriteLoop room | file_step
  exact all e run ok

end RustM4.Configured.SourceRecording
