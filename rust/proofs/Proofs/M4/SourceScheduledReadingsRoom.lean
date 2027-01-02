import Proofs.M4.SourceOpeningBudget
import Proofs.M4.SourceScheduledReadingsResolved

/-! On 64 bit, short lists and the limits of the meter leave room for the
collection. Nothing here asks for a complete rewrite: every result of a
clean resolution has the scopes, the facts and the limits of its settlement. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2 SourceAdmission.SourceBranches
open Access.Root
open SourceScheduledChecks (Stood Narrow Roomy left unread due)

/-- Every resolution keeps the scopes and the facts of its settlement and
works with its meter. -/
theorem settled {l : Loaded} {a b : Analysis} (h : Stood l a b) :
    ∃ k m, Schedule.Settled l a b.scopes b.facts k m ∧ Aged a.meter m ∧ Aged m b.meter := by
  obtain ⟨_,start⟩ := h.start
  obtain ⟨k,m,g,t,p,c,n,_,_,proof⟩ := SourceRecording.solved h.input start h.run h.clear
  obtain ⟨one,two,three⟩ := clocks proof.stages
  exact ⟨k,m,proof.stages.toSettled,one,two.trans three⟩

/-- A new meter grants at most four reads for every unit of work. -/
private theorem sized_reads {z : budget.Size} {p : budget.Policy} {m : budget.Meter}
    (run : budget.Meter.sized z p = .ok m) : m.max_reads.val ≤ 4 * m.max_work.val := by
  rw [budget.Meter.sized] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨size,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨i,grow,run⟩ := returned run
  obtain ⟨_,more,run⟩ := returned run
  obtain ⟨j,grow',run⟩ := returned run
  obtain ⟨_,more',run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective more
  cases Result.ok_injective more'
  cases Result.ok_injective run
  obtain ⟨_,again,one⟩ := HostRules.Cost.scaled size 1024#usize
  cases Result.ok_injective (again.symm.trans grow)
  obtain ⟨_,again',two⟩ := HostRules.Cost.scaled size 4096#usize
  cases Result.ok_injective (again'.symm.trans grow')
  have three := Structural.saturated i 16384#usize
  have four := Structural.saturated j 65536#usize
  rw [show (1024#usize : Usize).val = 1024 from rfl] at one
  rw [show (4096#usize : Usize).val = 4096 from rfl] at two
  rw [show (16384#usize : Usize).val = 16384 from rfl] at three
  rw [show (65536#usize : Usize).val = 65536 from rfl] at four
  dsimp only
  omega

/-- The read limit is four times the original work allowance at most.
The source cap can separately reduce work on a 32-bit target. -/
private theorem opened_reads {l : Loaded} {a : Analysis} {old root}
    (run : katlang_kernel.begin l = .ok (a,old,root)) (clean : a.meter.failure = none) :
    a.meter.max_reads.val ≤ 687194832896 ∧
      (Usize.max ≠ 4294967295 → a.meter.max_reads.val ≤ 4 * a.meter.max_work.val) := by
  obtain ⟨size,base,_,made,live,frame,work⟩ := opening_budget run clean
  have bound := SourceReachedSettlement.sized_work made live
  have reads : a.meter.max_reads = base.max_reads := by rw [frame]
  rw [reads]
  refine ⟨(sized_reads made).trans (Nat.mul_le_mul_left 4 bound),?_⟩
  intro wide
  have big := SourceScheduledRewriting.wide_max wide
  rw [work,Nat.min_eq_left (by omega)]
  exact sized_reads made

/-- The bodies of a resolved program stay in the order of the opening, each one once. -/
theorem settled_order (wide : Usize.max ≠ 4294967295) {l : Loaded} {a b : Analysis}
    (h : Stood l a b) : b.scopes.order.val.length ≤ a.program.bodies.val.length := by
  obtain ⟨k,m,state,_,two⟩ := settled h
  have done := SourceScheduledRewriting.ready (SourceScheduledResolution.narrow_room wide)
    (SourceScheduledResolution.fallback_room wide) state (two.clean h.clear)
  have once : b.scopes.order.val.Nodup := done.ended.order ▸ done.housed.once
  have inside : b.scopes.order.val.map (·.val) ⊆ List.range a.program.bodies.val.length := by
    intro i hit
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
    exact List.mem_range.mpr (h.facts.ground.listed x mem)
  have each : (b.scopes.order.val.map (·.val)).Nodup :=
    once.map fun _ _ same => UScalar.eq_of_val_eq same
  simpa using (each.subperm inside).length_le

/-- No stored list of a resolved program is longer than 100000000 entries. -/
def Short : Prop := ∀ l a b, Stood l a b → Narrow b.program 100000000

/-- On 64 bit, short lists leave room for the collection. -/
theorem roomy_of (wide : Usize.max ≠ 4294967295) (short : Short) : Roomy := by
  intro l a b h
  obtain ⟨k,m,state,one,two⟩ := settled h
  obtain ⟨old,start⟩ := h.start
  have clean := one.clean (two.clean h.clear)
  have work := SourceReachedSettlement.opened_work start clean
  have reads := (opened_reads start clean).1
  have big := SourceScheduledRewriting.wide_max wide
  have count := h.sized.count
  have order := settled_order wide h
  have bodies : a.program.bodies.val.length = b.program.bodies.val.length :=
    h.facts.stable.fixed.length.symm
  rw [← one.work,← two.work] at work
  rw [← one.reads,← two.reads] at reads
  have rest : left b.meter ≤ 171798708224 := (Nat.sub_le _ _).trans work
  have free : unread b.meter ≤ 687194832896 := (Nat.sub_le _ _).trans reads
  refine ⟨100000000,short l a b h,?_,?_⟩
  · have := Nat.mul_le_mul_left 100000002 rest
    omega
  · have cap : due b.meter ≤ 4096 * (171798708224 + 687194832896) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add rest free)
    have all : (7 * 100000000 + 5) * b.scopes.order.val.length ≤ 700000005 * 33554432 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end RustM4.Configured.SourceScheduledReadings
