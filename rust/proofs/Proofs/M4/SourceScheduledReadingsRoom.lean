import Proofs.M4.SourceScheduledReadingsResolved

/-! On 64 bit, short lists and the limits of the meter leave room for the
collection. Nothing here asks for a complete rewrite: every result of a
clean resolution has the scopes, the facts and the limits of its settlement. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas.Std Result katlang_kernel RustM2 SourceAdmission.SourceBranches
open Access.Root
open SourceScheduledChecks (Stood Narrow Roomy left unread due)

/-- The prefix of a rewrite works with a meter of its own. -/
private theorem prefixed {a b : Analysis} (run : report_prefix a = .ok b) :
    b.scopes = a.scopes ∧ b.facts = a.facts ∧ b.meter = a.meter := by
  unfold report_prefix at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨_,_,_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨rfl,rfl,rfl⟩
    · cases Result.ok_injective run
      exact ⟨rfl,rfl,rfl⟩
  · cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl⟩

/-- Every resolution keeps the scopes and the facts of its settlement and
works with its meter. -/
theorem settled {l : Loaded} {a b : Analysis} (h : Stood l a b) :
    ∃ k m, Schedule.Settled l a b.scopes b.facts k m ∧ Aged a.meter m ∧ Aged m b.meter := by
  have run := h.run
  unfold resolve at run
  obtain ⟨⟨s,f,k,m⟩,settle,run⟩ := returned run
  obtain ⟨d,_,run⟩ := returned run
  obtain ⟨x,_,run⟩ := returned run
  obtain ⟨⟨g,t⟩,_,run⟩ := returned run
  obtain ⟨⟨p,n,c⟩,choose,run⟩ := returned run
  obtain ⟨⟨r,q,u,z⟩,rewritten,run⟩ := returned run
  obtain ⟨⟨q',z',u',e,r'⟩,told,tail⟩ := returned run
  clear run
  have same : z' = z := by
    clear tail
    revert told
    split
    · intro told
      obtain ⟨w,_,told⟩ := returned told
      obtain ⟨⟨v,o⟩,_,told⟩ := returned told
      cases Result.ok_injective told
      rfl
    · intro told
      cases Result.ok_injective told
      rfl
  subst same
  have one : Aged m n := by
    revert choose
    split
    · intro choose
      obtain ⟨⟨_,_,_⟩,call,choose⟩ := returned choose
      cases Result.ok_injective choose
      exact (Limit.signature_complete ..).run _ call
    · intro choose
      cases Result.ok_injective choose
      exact .refl _
  have two : Aged n z' := (Limit.rewrite_apply ..).run _ rewritten
  have state : Schedule.Settled l a s f k m := ⟨h.input,h.start,settle⟩
  have first : Aged a.meter m := (Limit.structure_settle ..).run _ settle
  have done : b.scopes = s ∧ b.facts = f ∧ b.meter = z' := by
    obtain ⟨_,_,run⟩ := returned tail
    clear tail
    dsimp only at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨rfl,rfl,rfl⟩
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact ⟨rfl,rfl,rfl⟩
      split at run
      · obtain ⟨_,call,run⟩ := returned run
        cases Result.ok_injective run
        exact prefixed call
      cases Result.ok_injective run
      exact ⟨rfl,rfl,rfl⟩
    split at run
    · obtain ⟨_,call,run⟩ := returned run
      cases Result.ok_injective run
      exact prefixed call
    cases Result.ok_injective run
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨scopes,facts,meter⟩ := done
  rw [scopes,facts,meter]
  exact ⟨k,m,state,first,one.trans two⟩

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

/-- The read limit of a clean opening. -/
private theorem opened_reads {l : Loaded} {a : Analysis} {old root}
    (run : katlang_kernel.begin l = .ok (a,old,root)) (clean : a.meter.failure = none) :
    a.meter.max_reads.val ≤ 4 * a.meter.max_work.val := by
  rw [katlang_kernel.begin] at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨m,made,run⟩ := returned run
  obtain ⟨m1,stop,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨m2,_⟩,pick,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  dsimp only at clean ⊢
  have same : m2 = m1 := by
    split at pick
    · cases Result.ok_injective pick; rfl
    obtain ⟨_,_,pick⟩ := returned pick
    cases Result.ok_injective pick
    rfl
  subst same
  have kept : m2 = m := by
    split at stop
    · obtain ⟨_,again,_,dead⟩ :=
        SourceScheduledSettlement.finishes (SourceReachedSettlement.Agreed.halt_runs m budget.Stop.Cancelled)
      cases Result.ok_injective (again.symm.trans stop)
      exact absurd clean dead
    · exact (Result.ok_injective stop).symm
  subst kept
  rw [budget.Meter.new] at made
  obtain ⟨_,_,made⟩ := returned made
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
  have reads := opened_reads start clean
  have big := SourceScheduledRewriting.wide_max wide
  have count := h.sized.count
  have order := settled_order wide h
  have bodies : a.program.bodies.val.length = b.program.bodies.val.length :=
    h.facts.stable.fixed.length.symm
  rw [← one.work,← two.work] at work reads
  rw [← one.reads,← two.reads] at reads
  have rest : left b.meter ≤ 171798708224 := (Nat.sub_le _ _).trans work
  have free : unread b.meter ≤ 687194832896 := (Nat.sub_le _ _).trans (by omega)
  refine ⟨100000000,short l a b h,?_,?_⟩
  · have := Nat.mul_le_mul_left 100000002 rest
    omega
  · have cap : due b.meter ≤ 4096 * (171798708224 + 687194832896) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add rest free)
    have all : (7 * 100000000 + 5) * b.scopes.order.val.length ≤ 700000005 * 33554432 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end RustM4.Configured.SourceScheduledReadings
