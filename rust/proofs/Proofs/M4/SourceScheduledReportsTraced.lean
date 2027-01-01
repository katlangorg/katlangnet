import Proofs.M4.SourceScheduledReportsFiling
import Proofs.M4.NoticeCalls

/-! Detection files an import only through its unit and walk. This holds for
every finished run, so the later reports start from a short table. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std katlang_kernel Access.Root

variable {α β : Type} {g : graph.Graph} {s t : reports.Reports}

private class Sink (α : Type) where
  bag : α → reports.Reports

private instance : Sink reports.Reports := ⟨fun r => r⟩
private instance {β : Type} : Sink (reports.Reports × β) := ⟨fun p => p.1⟩
private instance (priority := low) {α β : Type} [Sink β] : Sink (α × β) := ⟨fun p => Sink.bag p.2⟩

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

private theorem halted [Sink α] (e : Error) : Keeps g s (Result.fail e : Result α) := by
  simp [Keeps,Returns]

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
  | with_reducible_and_instances apply halted
  | ((with_reducible_and_instances apply done); rfl)
  | with_reducible_and_instances apply problem
  | (with_reducible_and_instances apply chain; rotate_left; port_arg)
  | (with_reducible_and_instances apply skip; port_arg)
  | split
  | simp only [RustM4.Reporting.Pass.pair,Function.uncurry])

private theorem detect (self n issue) : Keeps g self (reports.detection.Reports.detect self g n issue) := by
  unfold reports.detection.Reports.detect
  repeat' file_step

set_option maxHeartbeats 800000 in
private theorem read (s f m n self gains) :
    Keeps g self (reports.detection.read g s f m n self gains) := by
  unfold reports.detection.read
  repeat' first | with_reducible_and_instances apply detect | file_step

set_option maxHeartbeats 800000 in
private theorem grace (s f m n state self) :
    Keeps g self (reports.detection.grace g s f m n state self) := by
  unfold reports.detection.grace
  repeat' first | with_reducible_and_instances apply detect | file_step

set_option maxHeartbeats 800000 in
private theorem expression (state s f m n self) :
    Keeps g self (reports.detection.State.expression state g s f m n self) := by
  unfold reports.detection.State.expression
  repeat' first | with_reducible_and_instances apply read | with_reducible_and_instances apply grace | file_step

set_option maxHeartbeats 1200000 in
private theorem closedLoop (s f m id) : ∀ it self gains missing,
    Keeps g self (reports.detection.closed_loop it g s f m id self gains missing) := by
  apply reports.detection.closed_loop.fixpoint_induct g s f m id
    (motive := fun loop => ∀ it self gains missing, Keeps g self (loop it self gains missing))
  · frame_admissible
  intro loop ih it self gains missing
  dsimp only
  repeat' first | apply ih | with_reducible_and_instances apply detect | file_step

private theorem closed (s f m id self gains) :
    Keeps g self (reports.detection.closed g s f m id self gains) := by
  unfold reports.detection.closed
  repeat' first | with_reducible_and_instances apply closedLoop | file_step

set_option maxHeartbeats 1200000 in
private theorem targetsLoop (s f id own written) : ∀ it self,
    Keeps g self (reports.detection.targets_loop it g s f id own self written) := by
  apply reports.detection.targets_loop.fixpoint_induct g s f id own written
    (motive := fun loop => ∀ it self, Keeps g self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | with_reducible_and_instances apply detect | file_step

private theorem targets (s f id own self) :
    Keeps g self (reports.detection.targets g s f id own self) := by
  unfold reports.detection.targets
  repeat' first | with_reducible_and_instances apply targetsLoop | file_step

set_option maxHeartbeats 1400000 in
private theorem step (room : 4 * (units g).length < Usize.max) (state s f m v self) :
    Keeps g self (reports.detection.State.step state g s f m v self) := by
  unfold reports.detection.State.step
  repeat' first
    | with_reducible_and_instances apply imported room
    | with_reducible_and_instances apply targets
    | with_reducible_and_instances apply closed
    | with_reducible_and_instances apply expression
    | with_reducible_and_instances apply grace
    | file_step

private theorem detectionLoop (room : 4 * (units g).length < Usize.max) (s f m) : ∀ self state,
    Keeps g self (reports.detection.Reports.detection_loop self g s f m state) := by
  apply reports.detection.Reports.detection_loop.fixpoint_induct g s f m
    (motive := fun loop => ∀ self state, Keeps g self (loop self state))
  · frame_admissible
  intro loop ih self state
  dsimp only
  repeat' first | apply ih | with_reducible_and_instances apply step room | file_step

/-- Whatever detection reports, the table of imports stays short. -/
theorem detection_files {s f m root decided} (room : 4 * (units g).length < Usize.max)
    (ok : Filed (units g) t.imports) {e : reports.Reports}
    (run : reports.detection.Reports.detection t g s f m root decided = .ok e) :
    Filed (units g) e.imports := by
  have all : Keeps g t (reports.detection.Reports.detection t g s f m root decided) := by
    unfold reports.detection.Reports.detection
    repeat' first | with_reducible_and_instances apply detectionLoop room | file_step
  exact all e run ok

end RustM4.Configured.SourceScheduledReports
