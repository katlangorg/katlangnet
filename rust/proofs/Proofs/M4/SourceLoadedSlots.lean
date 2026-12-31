import Proofs.M4.SourceRegistered
import Proofs.M4.MemberSource

/-! A splice can share a destination without sharing the member
handle. Track distinct handles in each owner's property vector
through every reached loader state, including unfinished loads. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire
open SourceImage.PropertyOwners

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

namespace LoadedSlots

private theorem initial (first : Departure 380 o l g n tasks) : Distinct g := by
  cases first with
  | @start _ _ base _ _ _ _ _ _ _ _ _ _ _ stage _ _ _ _ _ _ _ _ _ _ =>
    have root := Tracking.append _ _ _ _
      (show Tracking.State base base from ⟨PropertyOwners.empty _ stage.first,id⟩) _ stage.appended
    have installed := Tracking.install _ _ root _ stage.install
    exact installed.2 (Tracking.initial stage.first)

private theorem mark {i u} (prior : Distinct g) (edit : Marked g h i u) :
    Distinct h := by
  obtain ⟨a,bs,get,rfl,set⟩ := edit
  intro j b found
  change bs.val[j.val]? = some b at found
  rw [set] at found
  by_cases same : i.val = j.val
  · rw [←same,List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose] at found
    cases Option.some.inj found
    cases u <;> exact prior i a get
  rw [List.getElem?_set_ne same] at found
  exact prior j b found

private theorem flags {ps} (prior : Distinct g) (marks : SourceImage.Flags g ps h) :
    Distinct h := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (mark prior edit)

private theorem splice {node holder i} (prior : Distinct g)
    (edit : Replacement g h node holder i) : Distinct h := by
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := edit <;> exact prior

private theorem issued (listed : Listed g) (prior : Distinct g)
    (step : Issued l g r item k h out todo tasks) : Distinct h := by
  cases step with
  | unchanged same => rw [same]; exact prior
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    rw [tagged]
    have added := Tracking.append (base := g) _ _ _ _ ⟨listed,id⟩ _ put.appended.1
    exact mark (added.2 prior) put.tagged

theorem after (listed : Listed g) (prior : Distinct g)
    (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Distinct h := by
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact flags prior edits
  | fresh _ _ fetch =>
    have room := (before.loaded.booked.limits before.loaded.state.files).2
    exact issued listed prior (issued_stack room fetch)
  | cached _ _ _ _ hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ => exact splice prior edit
  | closed _ _ edit _ => exact splice prior edit

end LoadedSlots

theorem Journey.member_slots (path : Journey 380 o l g n units tasks) : Distinct g := by
  induction path with
  | beginAt first => exact LoadedSlots.initial first
  | advance prev before _ _ _ _ _ step _ _ ih =>
    exact LoadedSlots.after prev.registered.members ih (before.work _) step

end RustM4.SourceAdmission.SourceBranches
