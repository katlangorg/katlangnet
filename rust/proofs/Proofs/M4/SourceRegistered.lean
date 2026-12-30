import Proofs.M4.SourceChildAddresses
import Proofs.M4.SourceSlotPrice
import Proofs.M4.SourceAppendWiring

/-! Reachability here is by an actual prefix of loader steps.
Transport declaration owners and signature addresses across every
step of that prefix. No condition on the next scan is required. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

namespace Registered

theorem append {unit cap profile s root a left}
    (prior : Registered g) (put : Placed unit s g h root a left)
    (read : parser.parse (alloc.vec.Vec.deref s.text) cap profile = .ok s.tree)
    (index : Words.Indexed g.names)
    (fit : Lowering.Budget unit g (alloc.vec.Vec.deref s.text) s.tree) : Registered h := by
  obtain ⟨sound,lists⟩ := source_append_wiring read index fit prior.sound prior.nested
    put.appended.1
  obtain ⟨xs,get,blank⟩ := prior.empty
  have keep : Preserved g h := put.appended.2.2.1
  have owners := PropertyOwners.append _ _ _ _ prior.members _ put.appended.1
  exact ⟨⟨xs,keep.2.2.2.2.1 _ _ get,blank⟩,sound,lists,owners⟩

private theorem flags {ps} (prior : Registered g) (marks : SourceImage.Flags g ps h) :
    Registered h := by
  induction marks with
  | none => exact prior
  | next edit _ ih => exact ih (prior.mark edit)

private theorem issued (prior : Registered g) (cap : Capacity g (spare 380 l))
    (step : Issued l g r item k h out todo tasks) : Registered h := by
  cases step with
  | unchanged same =>
    rw [same]
    exact ⟨prior.empty,⟨prior.sound.blank,prior.sound.bodies,prior.sound.members⟩,
      prior.nested,prior.members⟩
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
    exact (prior.append put read ready.indexed fit).mark put.tagged

theorem after (prior : Registered g) (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Registered h := by
  have files := before.loaded.state.files
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.flags edits
  | fresh _ _ fetch =>
    have room := (before.loaded.booked.limits files).2
    exact prior.issued before.loaded.state.reserve.graph (issued_stack room fetch)
  | cached _ _ entry root hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ => exact prior.splice (file_root files entry root) edit
  | closed frame _ edit _ => exact prior.splice (file_root files frame.entry frame.root) edit

end Registered

theorem Journey.registered (path : Journey 380 o l g n units tasks) : Registered g := by
  induction path with
  | beginAt first => exact Registered.initial first
  | advance _ before _ _ _ _ _ step _ _ ih => exact ih.after (before.work _) step

end RustM4.SourceAdmission.SourceBranches
