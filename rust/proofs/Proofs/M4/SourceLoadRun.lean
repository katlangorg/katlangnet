import Proofs.M4.SourceLoadStep

/-! States reached from the actual successful root scan. The history
records only completed steps. The next task's site facts must still
be established before calling the one-step theorem. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

inductive Departure (price : Nat) (o : Origin) :
    Loader → graph.Graph → reports.Reports → List Step → Prop where
  | start {t cap g h root a n l names} {xs : Sites} :
      CallerTables.Fits o.ops (some o.table) → ¬Loading.Over t (some o.table) →
      parser.parse t cap o.profile = .ok o.doc → o.doc.diagnostics.errors.val = 0 →
      Initial t o.doc o.ops g h o.prelude o.graph → o.region = Lowering.baseOf 0#usize g →
      o.doc.root = some root → graph.Graph.property o.graph o.prelude.directive = .ok a →
      reports.Reports.new o.doc.diagnostics = .ok n →
      Loader.new o.graph (settings t o.doc o.profile a.name) o.table =
        .ok (l,{o.graph with names}) →
      Resources.Built o.graph (settings t o.doc o.profile a.name) o.table l names →
      modules.discover.sites {o.graph with names} l.directive (Imported.start root) = .ok xs →
      Linked price o.table o.graph l {o.graph with names} [] (Loading.visits top xs.val) →
      ∀ w, Stack w (Loading.visits top xs.val) →
        Departure price o {l with work := w} {o.graph with names} n (Loading.visits top xs.val)

inductive Journey (price : Nat) (o : Origin) :
    Loader → graph.Graph → reports.Reports → List graph.Unit → List Step → Prop where
  | beginAt {l g n tasks} : Departure price o l g n tasks → Journey price o l g n [] tasks
  | advance {l g n units x todo w k h out ids tasks} :
      Journey price o l g n units (x :: todo) → Walking price o l g units (x :: todo) →
      l.state.cancelled = false → walk.Pending.pop l.work = .ok (some x,w) → Stack w todo →
      AtHead o {l with work := w} g x →
      Loader.step {l with work := w} g n o.table x = .ok (k,h,out) →
      Effect o {l with work := w} g n units todo x k h out ids tasks →
      Walking price o k h ids tasks → Stack k.work tasks → Journey price o k h out ids tasks

def Heads (price : Nat) (o : Origin) :=
  ∀ l g n units x todo, Journey price o l g n units (x :: todo) →
    Walking price o l g units (x :: todo) → l.state.cancelled = false →
    ∀ w, walk.Pending.pop l.work = .ok (some x,w) → Stack w todo →
      AtHead o {l with work := w} g x

def Following (price : Nat) (o : Origin) : Rule :=
  fun l g n tasks => ∃ units, Journey price o l g n units tasks ∧ Walking price o l g units tasks

variable {price : Nat} {o : Origin}

theorem Following.next (fit : CallerTables.Fits o.ops (some o.table))
    (rate : Rate price) (cost : ScanRate price) (known : Heads price o) :
    Next o.table (Following price o) := by
  intro l g n x todo state live w pop tail
  obtain ⟨units,path,ready⟩ := state
  have head := known l g n units x todo path ready live w pop tail
  obtain ⟨k,h,out,ids,tasks,call,change,after,work,less⟩ :=
    (ready.work w).take fit rate cost head tail n
  exact ⟨k,h,out,tasks,call,⟨ids,.advance path ready live pop tail head call change after work,
    after⟩,work,less⟩

theorem Following.plan {l g n tasks} (fit : CallerTables.Fits o.ops (some o.table))
    (rate : Rate price) (cost : ScanRate price) (known : Heads price o)
    (departure : ∀ w, Stack w tasks → Departure price o {l with work := w} g n tasks)
    (ready : ∀ w, Stack w tasks → Walking price o {l with work := w} g [] tasks) :
    Plan o.table o.result l g n tasks (Following price o) where
  initial w stack := ⟨[],.beginAt (departure w stack),ready w stack⟩
  step := Following.next fit rate cost known
  ordinary _ _ _ state := state.choose_spec.2.loaded.result
  interrupted _ _ _ _ _ state _ := state.choose_spec.2.loaded.result

end RustM4.SourceAdmission.SourceBranches
