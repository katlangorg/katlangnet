import Proofs.M4.SourceRegistered
import Proofs.M4.SourceAppendForest

/-! Child pattern slots stay distinct when a module adds more
lists. The declaration heads can still point at the same slot.
At every reached loader state the forest and the address bounds
give the initial set of head lists for the scope builder. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

namespace LoadedHeads

theorem initial {price} (first : Departure price o l g n tasks) : Forest.Safe g := by
  cases first with
  | start _ _ read _ stage _ _ _ _ _ _ _ _ _ _ =>
    have ready := (Forest.Step.install stage.install).keeps (Forest.lowered stage read)
    exact ⟨ready.blank,ready.unique,ready.bounded,ready.stored⟩

private theorem mark {id unit} (prior : Forest.Safe g) (edit : Marked g h id unit) :
    Forest.Safe h := by
  obtain ⟨a,bs,get,rfl,set⟩ := edit
  refine ⟨prior.blank,prior.unique,prior.bounded,?_⟩
  intro b hit
  change b ∈ bs.val at hit
  rw [set] at hit
  rcases List.mem_or_eq_of_mem_set hit with old|rfl
  · exact prior.stored _ old
  have ready := prior.stored a (List.mem_of_getElem? get)
  cases unit <;> exact ready

private theorem splice {node holder id} (prior : Forest.Safe g)
    (edit : Replacement g h node holder id) : Forest.Safe h := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;>
    exact ⟨prior.blank,prior.unique,prior.bounded,prior.stored⟩

private theorem flags {ps} (prior : Forest.Safe g) (marks : SourceImage.Flags g ps h) :
    Forest.Safe h := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (mark prior edit)

private theorem issued (prior : Forest.Safe g) (cap : Capacity g (spare 380 l))
    (step : Issued l g r item k h out todo tasks) : Forest.Safe h := by
  cases step with
  | unchanged same =>
    rw [same]
    exact ⟨prior.blank,prior.unique,prior.bounded,prior.stored⟩
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    rw [tagged]
    rw [← sent_cost count log 380] at cap
    obtain ⟨ready,amount⟩ := saved.budget clean allocation_rate cap
    have read := saved.parsed
    have same : s.text = text := congrArg modules.source.Source.text saved.entry
    rw [←same] at read
    have fit := Imported.budget (u := Imported.next l) read
      (ready.space.restrict (Nat.le_add_right _ _)) (by omega)
    exact mark (source_append_forest read prior ready.indexed fit put.appended.1).1 put.tagged

theorem after (prior : Forest.Safe g) (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Forest.Safe h := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact flags prior edits
  | fresh _ _ fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    exact issued prior before.loaded.state.reserve.graph (issued_stack room fetch)
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ => exact splice prior edit
  | closed _ _ edit _ => exact splice prior edit

end LoadedHeads

theorem Journey.forest (path : Journey 380 o l g n units tasks) : Forest.Safe g := by
  induction path with
  | beginAt first => exact LoadedHeads.initial first
  | advance _ before _ _ _ _ _ step _ _ ih => exact LoadedHeads.after ih (before.work _) step

theorem Journey.heads (path : Journey 380 o l g n units tasks) :
    ∃ front, Ownership.HeadLists.Roots g front :=
  path.forest.separate.frontier path.registered.sound path.registered.nested

end RustM4.SourceAdmission.SourceBranches
