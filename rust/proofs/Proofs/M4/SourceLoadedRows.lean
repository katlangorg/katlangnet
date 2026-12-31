import Proofs.M4.SourceLoadedSlots
import Proofs.M4.SourceRowRoots
import Proofs.M4.SourceRowSeparate

/-! Row accounting along a prefix of the production loader. Only
the installation of a fresh document has to pay for new rows.
A refused request may still add names to the arena. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire
open Configured.Absent SourceImage.Discovery

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

namespace LoadedRows

def Mounts : Prop :=
  ∀ {u s g h root a left cap profile}, Placed u s g h root a left →
    parser.parse (alloc.vec.Vec.deref s.text) cap profile = .ok s.tree →
    s.tree.diagnostics.errors.val = 0 →
    Words.Indexed g.names → Lowering.Budget u g (alloc.vec.Vec.deref s.text) s.tree →
    Wiring.Sound g → Paid g → Paid h ∧ Unassigned h root

theorem initial (first : Departure 380 o l g n tasks) : Tables l g [] := by
  cases first with
  | start _ _ read _ stage _ _ _ _ _ _ _ _ _ _ =>
    have safe := of_safe ((Bill.Post.install stage.install).keeps (Bill.lowered stage read))
    exact ⟨⟨safe.blank,safe.physical,safe.references,safe.arms⟩,by simp⟩

private theorem issued (mount : Mounts) (prior : Tables k g units)
    (sound : Wiring.Sound g) (cap : Capacity g (spare 380 l))
    (added : ∀ u ∈ ids, u ∈ units ∨ (u = Imported.next l ∧ todo.length < tasks.length))
    (step : Issued l g r item k h out todo tasks) : Tables k h ids := by
  cases step with
  | unchanged same =>
    rw [same]
    have paid := prior.paid
    refine ⟨⟨paid.blank,paid.physical,paid.references,paid.arms⟩,?_⟩
    intro u mem
    exact prior.roots u ((added u mem).resolve_right (fun eq => Nat.lt_irrefl _ eq.2))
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
    obtain ⟨paid,free⟩ := mount put read clean ready.indexed fit sound prior.paid
    refine ⟨paid.mark put.tagged,?_⟩
    intro u mem
    rcases added u mem with old | ⟨rfl,_⟩
    · obtain ⟨src,id,hit,rooted,clear⟩ := prior.roots u old
      exact ⟨src,id,hit,rooted,(clear.preserved put.appended.2.2.1).mark put.tagged⟩
    exact ⟨_,root,record,rfl,free.mark put.tagged⟩

theorem after (mount : Mounts) (prior : Tables l g units) (sound : Wiring.Sound g)
    (before : Walking 380 o l g units (x :: todo))
    (step : Effect o l g n units todo x k h out ids tasks) : Tables k h ids := by
  have later := step.retained before
  have files := before.loaded.state.files
  cases step with
  | refused => exact prior.retain later
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact (prior.flags edits).retain later
  | fresh _ _ fetch =>
    have room := (before.loaded.booked.limits files).2
    exact issued mount (prior.retain later) sound before.loaded.state.reserve.graph
      (fetch_units fetch) (issued_stack room fetch)
  | cached _ _ entry root hit =>
    cases hit with
    | over => exact prior.retain later
    | paid _ _ _ edit _ =>
      exact (prior.splice entry root (files.rooted _ _ entry (by simp [root])) edit).retain later
  | closed frame _ edit _ =>
    exact (prior.splice frame.entry frame.root
      (files.rooted _ _ frame.entry (by simp [frame.root])) edit).retain later

end LoadedRows

theorem Journey.row_tables (path : Journey 380 o l g n units tasks)
    (mount : LoadedRows.Mounts) : LoadedRows.Tables l g units := by
  induction path with
  | beginAt first => exact LoadedRows.initial first
  | @advance l g n units x todo w _ _ _ _ _ prev before _ _ _ _ _ step _ _ ih =>
    have prevTables : LoadedRows.Tables {l with work := w} g units := ⟨ih.paid,ih.roots⟩
    exact LoadedRows.after mount prevTables prev.registered.sound (before.work w) step

theorem Journey.separate (path : Journey 380 o l g n units tasks)
    (mount : LoadedRows.Mounts) : Ownership.RowStorage.Separate g :=
  (path.row_tables mount).paid.separate path.registered.members path.member_slots

end RustM4.SourceAdmission.SourceBranches
