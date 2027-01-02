import Proofs.M4.SourceRecordingStamp
import Proofs.M4.SourceRecordingWidth
import Proofs.M4.SourceRecordingDepth
import Proofs.M4.SourceScheduledChecksIdentify
import Proofs.M4.SourceScheduleArena

/-! The second identification of a resolved program. The walk ends on the parts
below the root and every part comes after its children, so its key finds all
labels. A body that it registers changes its identity only. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2 Structural Written Written.Keys
open SourceScheduledSettlement (returns finishes via index_runs iter_runs)
open SourceScheduledReports SourceScheduledChecks ParentGraph Admit.Walk
open SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Elections wide_max)
open Clauses (empty_access)
open Clauses.CopyKeys (Ready Filled)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {l : Loaded} {a b : Analysis} {g g₀ : graph.Graph} {r : Network} {n : Nat}

private theorem marks (plan : Whole g₀ r) (bounds : Room g₀ empty_access) {ps : List Part} :
    ∀ {it H g k xs}, Rest it ps → Finishes r (xs ++ ps) → xs ++ ps ⊆ r.nodes → Same g₀ g →
      Ajar H k → Limit H.exact (3 * ps.length + n) → Labelled g₀ H.exact xs →
      k + ps.length ≤ Usize.max →
        ∃ q, admission.history.History.identify_loop it H g empty_access = .ok q := by
  induction ps with
  | nil =>
    intro it H g k xs rest _ _ _ _ _ _ _
    rw [admission.history.History.identify_loop,exhausted rest,bind_ok]
    exact ⟨_,rfl⟩
  | cons p ps ih =>
    intro it H g k xs rest order inside S T room known width
    obtain ⟨next,get,tail⟩ := RustM2.more rest
    have here : p ∈ r.nodes := inside (List.mem_append_right _ List.mem_cons_self)
    have before := HostRules.Regions.next_part order
    have ready := known.ready plan here before
    simp only [List.length_cons] at room width
    obtain ⟨u,run,good,space,keep,label⟩ := Clauses.CopyKeys.visit (n := 3 * ps.length + n + 1)
      (S.children (plan.arcs p here)) T.exact (S.room bounds) (smaller room (by omega)) (S.ready ready)
    have order' : Finishes r ((xs ++ [p]) ++ ps) := by simpa using order
    have inside' : (xs ++ [p]) ++ ps ⊆ r.nodes := by simpa using inside
    have more : ∀ v : admission.written.Shapes, v.table = u.table → Labelled g₀ v (xs ++ [p]) := by
      intro v same q hit
      have moved : ∀ q, AvailablePart g₀ u q → AvailablePart g₀ v q := by
        intro q old
        have : Includes u v := by
          intro a b x entry
          unfold Class at entry ⊢
          rwa [same]
        exact this.part old
      rcases List.mem_append.mp hit with old | new
      · exact moved q (keep.part (known q old))
      cases List.mem_singleton.mp new
      exact moved p (S.symm.available label)
    rw [admission.history.History.identify_loop,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok]
    have mark : Ajar {H with exact := u} k := ⟨good,T.original,T.unloaded,T.few⟩
    have plain : ∃ q, admission.history.History.identify_loop next {H with exact := u} g
        empty_access = .ok q :=
      ih tail order' inside' S mark (smaller space (by omega)) (more u rfl) (by omega)
    cases p with
    | Body j =>
      dsimp only
      have arcs := S.children (plan.arcs _ here)
      have ready' : Ready g u (r.children (.Body j)) := by
        intro e hit
        have old := S.ready ready e hit
        revert old
        cases e.part with
        | Body => exact id
        | _ => exact fun old => keep.part old
      generalize r.children (.Body j) = es at arcs ready'
      cases arcs with
      | body read =>
        have small := space.catalog
        obtain ⟨⟨w,h⟩,call,same,open_,table,grown⟩ :=
          finishes (register_runs mark read ready' label (by omega) (by dsimp only; omega))
        dsimp only at same open_ table grown
        rw [call,bind_ok]
        simp only [uncurry_apply_pair]
        exact ih tail order' inside' (S.trans same) open_
          ⟨by omega,by rw [table]; have := space.table; omega⟩ (more w.exact table) (by omega)
    | _ => exact plain

/-- The tables of a sized program leave room for every key. -/
private theorem keys_room (size : Sized l g) : Room g empty_access := by
  have cap := RustM3.Driver.platform
  have cells := size.arena.size
  unfold Host.Storage.cells at cells
  obtain ⟨i,_,low⟩ := size.root
  obtain ⟨ns,_,eq⟩ := RustM2.push g.nodes ⟨.Block i,none,none⟩ (by omega)
  have room := (size.arena.wrap size.listed size.once size.arms size.count low eq).2.1
  exact ⟨room.declarations,room.branches,room.patterns,room.comparisons⟩

/-- The second identification of a resolved program returns. -/
theorem source_reidentified (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) (short : Shortened) : Reidentifying := by
  intro l a b state used
  have start := state.start
  obtain ⟨old,start⟩ := start
  obtain ⟨k,m,g,t,h,c,n,e,o,R⟩ := reached wide narrow few elect state.input start state.run state.clear
  have big := wide_max wide
  have size := state.sized
  obtain ⟨nodes,lists⟩ := R.width wide elect
  have count := parts_size b.program
  have bodies := size.count
  obtain ⟨⟨exact,room,original,unloaded⟩,fresh⟩ := retained_room R.stages.toSettled used
    (n := 3 * (parts b.program).length) (by omega) R.kept
  suffices run : ∃ y, admission.history.History.identify b.deferred.history b.program b.scopes
      empty_access = .ok y by
    obtain ⟨y,run⟩ := run
    unfold materialization.Deferred.identify
    change ∃ y, Aeneas.Std.bind (admission.history.History.identify _ _ _ empty_access) _ = .ok y
    rw [run,bind_ok]
    exact ⟨_,rfl⟩
  unfold admission.history.History.identify
  simp only [scope.Index.len,bind_ok]
  split
  · exact ⟨_,rfl⟩
  rw [SourceScheduledTables.first_order,bind_ok]
  cases head : b.scopes.order.val[(0#usize : Usize).val]? with
  | none => exact ⟨_,rfl⟩
  | some i =>
    have mem := List.mem_of_getElem? head
    have deep := (source_grounded wide narrow few elect short state).1 i mem
    obtain ⟨d,_,form,_,all,_⟩ := size.addressed.profile .Source
    obtain ⟨m,below⟩ := deep.height form all
    have here : .Body i ∈ d.nodes := all ▸ (Host.Storage.within ..).mpr deep.stored
    obtain ⟨r,plan,top,below'⟩ := whole form size.listed.1
      (SourceAdmission.Scan.published size.listed size.once) here below
    obtain ⟨o,walk,order,distinct,inside⟩ := plan.traversed top
    have few' : o.after.val.length ≤ (parts b.program).length :=
      (distinct.subperm fun p hit =>
        (reached_parts form all size.listed.1 here (below' p (inside hit)).2).1).length_le
    obtain ⟨s,again,ready,classes,labels⟩ := finishes (restart_runs exact.listed)
    obtain ⟨it,iter,rest⟩ := finishes (iter_runs o.after)
    obtain ⟨q,run⟩ := marks (n := 0) plan (keys_room size) (H := {b.deferred.history with exact := s})
      (xs := []) rest order inside (.refl _) ⟨ready,original,unloaded,fresh⟩
      ⟨by rw [classes]; omega,by rw [labels]; omega⟩ (by intro q hit; simp at hit) (by omega)
    dsimp only
    rw [walk,bind_ok,again,bind_ok,iter,bind_ok]
    exact ⟨_,run⟩

end RustM4.Configured.SourceRecording
