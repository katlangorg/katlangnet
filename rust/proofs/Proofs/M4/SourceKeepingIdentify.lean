import Proofs.M4.SourceKeepingDepth
import Proofs.M4.SourceRecordingStamp
import Proofs.M4.SourceScheduledChecksIdentify

/-! The second identification of a resolved program, on both widths. The walk ends on the parts below
the root and every part comes after its children, so its key finds all labels. Every part pays for
at most two entries of the exact table, and a body for one more, because only a body registers. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2 Structural Written Written.Keys
open SourceScheduledSettlement (returns finishes via index_runs iter_runs)
open SourceScheduledReports SourceScheduledChecks ParentGraph Admit.Walk
open SourceAdmission.SourceBranches
open SourceReplaying (Assured RowRoom)
open SourceRecording (Same Ajar register_runs retained_room)
open Clauses (empty_access)
open Clauses.CopyKeys (Ready Filled)
open Host.Storage (cells)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {l : Loaded} {a b : Analysis} {g g₀ : graph.Graph} {r : Network} {n : Nat}

/-- Only a body registers in the history. -/
private def owned : Part → Bool
  | .Body _ => true
  | _ => false

/-- The entries that the walk of these parts can add to the exact table. -/
private def price (ps : List Part) : Nat := 2 * ps.length + ps.countP owned

private theorem marks (plan : Whole g₀ r) (bounds : Room g₀ empty_access) {ps : List Part} :
    ∀ {it H g k xs}, Rest it ps → Finishes r (xs ++ ps) → xs ++ ps ⊆ r.nodes → Same g₀ g →
      Ajar H k → Limit H.exact (price ps + n) → Labelled g₀ H.exact xs →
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
    have cost : price (p :: ps) = 2 + (price ps + if owned p then 1 else 0) := by
      simp only [price,List.length_cons,List.countP_cons]
      omega
    rw [cost] at room
    simp only [List.length_cons] at width
    obtain ⟨u,run,good,space,keep,label⟩ := Clauses.CopyKeys.visit
      (n := price ps + (if owned p then 1 else 0) + n) (S.children (plan.arcs p here)) T.exact
      (S.room bounds) (smaller room (by omega)) (S.ready ready)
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
        have one : (if owned (.Body j) then 1 else 0) = 1 := rfl
        rw [one] at space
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

/-- A program has as many body parts as bodies. -/
private theorem bodies_owned (g : graph.Graph) :
    (Host.Storage.vertices g).countP owned = g.bodies.val.length := by
  have no {α : Type} (f : α → Part) (xs : List α) (h : ∀ x, owned (f x) = false) :
      (xs.map f).countP owned = 0 := by
    rw [List.countP_eq_zero]
    intro p hit
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
    simp [h]
  have yes {α : Type} (f : α → Part) (xs : List α) (h : ∀ x, owned (f x) = true) :
      (xs.map f).countP owned = xs.length := by
    rw [List.countP_eq_length.mpr,List.length_map]
    intro p hit
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
    exact h x
  unfold Host.Storage.vertices
  simp only [List.countP_append,yes preflight.Part.Body _ fun _ => rfl,
    no preflight.Part.Level _ fun _ => rfl,no preflight.Part.Expr _ fun _ => rfl,
    no (fun r => preflight.Part.Rows r true) _ fun _ => rfl,
    no (fun r => preflight.Part.Rows r false) _ fun _ => rfl,
    no preflight.Part.Head _ fun _ => rfl,no preflight.Part.Patterns _ fun _ => rfl]
  simp [Host.Storage.addresses]

/-- **The second identification of a resolved program returns.** -/
theorem source_kept_identity (q : Assured) (rows : RowRoom) (state : SourceKeeping.Stood l a b)
    (used : b.scopes.regions.val ≠ []) :
    ∃ y, materialization.Deferred.identify b.deferred b.program b.scopes
      (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,R⟩ := reached q rows state
  have cap := RustM3.Driver.platform
  have size := R.sized
  have small := R.small
  have bodies := size.count
  obtain ⟨⟨exact,room,original,unloaded⟩,fresh⟩ := retained_room R.chosen.toSettled used
    (n := 3070230528) (by omega) R.kept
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
    have deep := (R.grounded q).1 i mem
    obtain ⟨d,_,form,_,all,_⟩ := size.addressed.profile .Source
    obtain ⟨m,below⟩ := deep.height form all
    have here : .Body i ∈ d.nodes := all ▸ (Host.Storage.within ..).mpr deep.stored
    obtain ⟨r,plan,top,below'⟩ := whole form size.listed.1
      (SourceAdmission.Scan.published size.listed size.once) here below
    obtain ⟨o,walk,order,distinct,inside⟩ := plan.traversed top
    have part : o.after.val.Subperm (Host.Storage.vertices b.program) :=
      distinct.subperm fun p hit =>
        all ▸ (reached_parts form all size.listed.1 here (below' p (inside hit)).2).2
    have few := part.length_le
    have once := part.countP_le owned
    rw [Host.Storage.size] at few
    rw [bodies_owned] at once
    have paid : price o.after.val ≤ 3070230528 := by
      unfold price
      omega
    obtain ⟨s,again,ready,classes,labels⟩ := finishes (restart_runs exact.listed)
    obtain ⟨it,iter,rest⟩ := finishes (iter_runs o.after)
    obtain ⟨q,run⟩ := marks (n := 0) plan (keys_room size) (H := {b.deferred.history with exact := s})
      (xs := []) rest order inside (.refl _) ⟨ready,original,unloaded,fresh⟩
      ⟨by rw [classes]; omega,by rw [labels]; omega⟩ (by intro q hit; simp at hit) (by omega)
    dsimp only
    rw [walk,bind_ok,again,bind_ok,iter,bind_ok]
    exact ⟨_,run⟩

end RustM4.Configured.SourceKeeping
