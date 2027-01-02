import Proofs.M4.SourcePendingClock
import Proofs.M4.SourceCollectingReadings
import Proofs.M4.SourceCollectingSteps
import Proofs.M4.SourceScheduledReadingsSilent
import Proofs.M4.SourceScheduledReadingsOffers

/-! The check of a derived program. The structural check bounds the
nesting of its parts, the exposure gives levels that end, and the clock
bounds every table of the walk. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches
open SourceExposing
open SourceScheduledSettlement (returns finishes via)
open SourceScheduledChecks hiding Stored rowed Checking Reading
open SourceScheduledReadings (Ending rowed kept_new pile_new targets_aligned)
open exposure.checks (Task Denied)

variable {g : graph.Graph} {l : Loaded} {a b : Analysis} {d : materialization.Deferred}
  {s : scope.Scopes} {r : reports.Reports} {e : exposure.Exposure} {m : budget.Meter}
  {i : graph.Instance}

/-- A body whose kind has no output of its own has no rows. -/
private theorem silent_along (h : Derived l a b d g s r e m i) : ∀ x ∈ g.bodies.val,
    rowed x.kind = false → ∀ v, g.rows.val[x.output.val]? = some v → v.val = [] := by
  intro x hit kind v read
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp hit
  obtain ⟨y,old,_,one,two⟩ := stamped_body h.toStamped at_
  exact SourceScheduledReadings.rewritten_silent h.toStood h.complete y (List.mem_of_getElem? old)
    (one ▸ kind) v (by rw [(SourceScheduledReadings.storages h.toStamped).2.1,two]; exact read)

/-- The program that the walk checks. -/
private theorem walked (cap : Capped) (h : Derived l a b d g s r e m i) (ends : Ending b.program) :
    Checker.Walked a.program g s b.facts b.map e Usize.max := by
  obtain ⟨_,_,count,_⟩ := limits cap h
  have top : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  have room := h.toStamped.sized.arena.size
  unfold Host.Storage.cells at room
  exact ⟨h.toJudged.toCovered.mapped,SourceScheduledReadings.ends_along h.toStamped ends,by omega,
    le_rfl,(source_planned_emission l a b d g s r e m i h).ranked,by omega,silent_along h⟩

/-- The walk starts at a body of the program. -/
private theorem rooted (h : Derived l a b d g s r e m i) : Checker.Tasked g (.Body i) := by
  obtain ⟨j,f,root,low,lay,all,below⟩ := h.toMeasured.shallow
  cases Option.some.inj (root.symm.trans h.entry)
  exact ⟨300,(SourceScheduledReadings.nested_below lay 300).1 i
    (all ▸ (Host.Storage.within g _).mpr low) below⟩

/-- A new crossing of clauses has no path, and it stores no owner yet. -/
private theorem crossings_runs (room : (3 * g.bodies.val.length + left m : Nat) < Usize.max)
    {reads : exposure.clause.Reads} (fine : Aligned reads.pieces) (limit : Usize) :
    exposure.crossing.Crossings.new reads limit m ⦃ x =>
      left x.clock = left m ∧ Calm g Usize.max 0 x ⦄ := by
  unfold exposure.crossing.Crossings.new
  go kept_new Usize g.bodies.val.length 3 as known ⟨known1,blank,_⟩
  go kept_new Unit g.bodies.val.length 1 as owners ⟨owners1,none,_⟩
  have size := known1.full
  rw [blank] at size
  simp only [List.length_nil] at size
  refine returns rfl ⟨rfl,⟨known1,by simp [blank],?_,by simp,fine,.inl rfl⟩,
    .inr ⟨owners1.aligned,?_⟩⟩
  · simp
    omega
  · dsimp only
    rw [none]
    simp
    omega

/-- The check returns and denies stored reads. -/
theorem source_planned_checking (cap : Capped) : SourceExposing.Checking := by
  intro l a b d g s r e m i h ends
  have view := h.toJudged.toCovered.mapped
  obtain ⟨_,small,count,_⟩ := limits cap h
  have top : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  have work : left m ≤ m.max_work.val := Nat.sub_le _ _
  suffices all : exposure.checks.Exposure.check e g
      {scopes := s, facts := b.facts, map := b.map} b.selection i m ⦃ xs _ =>
        ∀ x ∈ xs.val, x.read.val < g.nodes.val.length ⦄ by
    obtain ⟨⟨xs,u⟩,run,low⟩ := finishes all
    exact ⟨xs,u,run,low⟩
  have empty : alloc.vec.Vec.is_empty s.regions = .ok (decide (s.regions.val.length = 0)) := by
    simp [alloc.vec.Vec.is_empty]
  unfold exposure.checks.Exposure.check
  dsimp only
  rw [empty,bind_ok]
  refine via (fun y : budget.Meter × exposure.clause.Reads =>
    left y.1 = left m ∧ Aligned y.2.pieces) ?_ ?_
  · split
    · unfold exposure.clause.Reads.none
      obtain ⟨t,new,ok,_⟩ := Ownership.empty exposure.clause.Piece
      rw [new,bind_ok,bind_ok]
      exact returns rfl ⟨rfl,ok⟩
    · obtain ⟨⟨q,t⟩,run,ok⟩ := source_planned_reading cap l a b d g s r e m i h ends
      rw [run,bind_ok,uncurry_apply_pair]
      have counters := congrArg left (PendingClock.source_pending_complete run).1
      exact returns rfl ⟨counters,ok⟩
  rintro ⟨time,reads⟩ ⟨same,fine⟩
  change left time = left m at same
  simp only [uncurry_apply_pair]
  go height_runs view.ground e.levels as n _
  simp only [lift,bind_ok]
  go pile_new (Checker.Tasked g) Usize.max as w none
  go kept_new Unit g.bodies.val.length 1 as u ⟨bodies,clear,_⟩
  go targets_aligned view.ground view.held h.facts.providers as ts offers
  go crossings_runs (g := g) (m := time) (by omega) fine _ as x ⟨rich,calm⟩
  go none.push_runs (rooted h) (by omega) le_rfl as w1 first
  have start : Checker.Going g Usize.max 0 0 0 0 0
      {work := w1, bodies := u, nodes := u, bundles := u, targets := ts
       denied := alloc.vec.Vec.new Denied, paths := x} := by
    have bare : u.entries.val.length = 0 := by rw [clear]; rfl
    have table : u.entries.val.length + left x.clock + 0 ≤ Usize.max := by omega
    exact ⟨bodies,⟨bodies.aligned,table⟩,⟨bodies.aligned,table⟩,offers,by
      dsimp only
      simp
      omega,by simp,calm,0+1,first,by dsimp only; omega⟩
  go Checker.walks_runs (walked cap h ends) _ _ (Nat.lt_succ_self _) start as ⟨xs,c⟩ low
  exact returns rfl low

end RustM4.Configured.SourceCollecting
