import Proofs.M4.SourceSheetResolutionReports

/-! A sufficient budget for the three stages. Count the *requested*
amounts, including unsuccessful attempts. The statements about costs
below do not assume any successful comparison with a meter limit. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open SourceSheetExposure

inductive Charges : budget.Meter → budget.Meter → Nat → Nat → Nat → Nat → Prop where
  | zero (m) : Charges m m 0 0 0 0
  | work {m t b i} : budget.Meter.spend m i = .ok (b,t) → Charges m t i.val 0 0 0
  | read {m t b i} : budget.Meter.read m i = .ok (b,t) → Charges m t 0 i.val 0 0
  | record {m t b i} : budget.Meter.record m i = .ok (b,t) → Charges m t 0 0 i.val 0
  | store {m t b i} : budget.Meter.allocate m i = .ok (b,t) → Charges m t 0 0 0 i.val
  | trans {m t u w r n s a b c d} : Charges m t w r n s → Charges t u a b c d →
      Charges m u (w+a) (r+b) (n+c) (s+d)

/-- All four counters, in their own units. -/
structure Space (m : budget.Meter) (w r n s : Nat) : Prop extends Room m w r where
  entries : m.entries.val + n ≤ m.max_entries.val
  storage : m.storage.val + s ≤ m.max_storage.val

variable {m t u : budget.Meter} {w r n s a b c d : Nat}

private theorem test {i x cap : Usize} (ok : x.val + i.val ≤ cap.val) :
    ¬ i > core.num.Usize.saturating_sub cap x := by
  simp only [UScalar.lt_equiv,RustM3.sub_val]
  omega

private theorem debit {i x cap : Usize} {n} (ok : x.val + (i.val + n) ≤ cap.val) :
    (core.num.Usize.saturating_add x i).val + n ≤ cap.val := by
  have large : cap.val ≤ Usize.max := by scalar_tac
  rw [RustM3.add_val _ _ (by omega)]
  omega

theorem Charges.leave (charges : Charges m t w r n s)
    (room : Space m (w+a) (r+b) (n+c) (s+d)) : Space t a b c d := by
  induction charges generalizing a b c d with
  | zero => simpa only [Nat.zero_add] using room
  | trans _ _ left right =>
    apply right
    apply left
    simpa only [Nat.add_assoc] using room
  | work run =>
    have yes := test (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) room.time)
    simp only [budget.Meter.spend,lift,bind_ok,yes,↓reduceIte,room.cancel] at run
    cases Result.ok_injective run
    exact ⟨⟨room.clear,debit room.time,by simpa using room.reads,rfl⟩,
      by simpa using room.entries,by simpa using room.storage⟩
  | read run =>
    have yes := test (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) room.reads)
    simp only [budget.Meter.read,lift,bind_ok,yes,↓reduceIte] at run
    cases Result.ok_injective run
    exact ⟨⟨room.clear,by simpa using room.time,debit room.reads,room.cancel⟩,
      by simpa using room.entries,by simpa using room.storage⟩
  | record run =>
    have yes := test (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) room.entries)
    simp only [budget.Meter.record,lift,bind_ok,yes,↓reduceIte] at run
    cases Result.ok_injective run
    exact ⟨⟨room.clear,by simpa using room.time,by simpa using room.reads,room.cancel⟩,debit room.entries,by simpa using room.storage⟩
  | store run =>
    have yes := test (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) room.storage)
    simp only [budget.Meter.allocate,lift,bind_ok,yes,↓reduceIte] at run
    cases Result.ok_injective run
    exact ⟨⟨room.clear,by simpa using room.time,by simpa using room.reads,room.cancel⟩,by simpa using room.entries,debit room.storage⟩

private theorem opening (o : Opening) : o.m.entries.val = 0 ∧ o.m.reads.val = 0 := by
  obtain ⟨_,call,frame,_⟩ := opening_base o.start
  rw [frame]
  rw [budget.Meter.new] at call
  obtain ⟨_,_,call⟩ := returned call
  rw [budget.Meter.sized] at call
  iterate 12 obtain ⟨_,_,call⟩ := returned call
  have first := congrArg (fun m : budget.Meter => (m.entries,m.reads)) (Result.ok_injective call)
  exact ⟨congrArg UScalar.val (Prod.mk.inj first).1.symm,
    congrArg UScalar.val (Prod.mk.inj first).2.symm⟩

/-- A quarter of each opening allowance for a single stage. The bound
depends on the loaded graph, including the fixed prelude. -/
def Quarter (o : Opening) (m t : budget.Meter) :=
  ∃ w r n s, Charges m t w r n s ∧ 4*w ≤ o.m.max_work.val ∧ 4*r ≤ o.m.max_reads.val ∧
    4*n ≤ o.m.max_entries.val ∧ 4*s ≤ o.m.max_storage.val

def Share (o : Opening) (m : budget.Meter) (k : Nat) :=
  Space m (k * (o.m.max_work.val / 4) + work o.p.worksheet)
    (k * (o.m.max_reads.val / 4) + lookups o.p.worksheet)
    (k * (o.m.max_entries.val / 4)) (k * (o.m.max_storage.val / 4))

variable {o : Opening}

theorem Opening.share (o : Opening) : Share o o.s.meter 3 := by
  obtain ⟨first,_,extra⟩ := allowance o.entry o.start
  obtain ⟨entries,reads⟩ := opening o
  have x := extra.time
  have y := extra.reads
  have zero := first
  rw [o.start.fields.clock]
  exact ⟨⟨extra.clear,by omega,by omega,extra.cancel⟩,by omega,by omega⟩

theorem Quarter.left {k} (paid : Quarter o m t) (room : Share o m (k+1)) :
    Share o t k := by
  obtain ⟨w,r,n,s,paid,x,y,z,h⟩ := paid
  unfold Share at room ⊢
  obtain ⟨⟨clear,time,reads,cancel⟩,entries,storage⟩ := room
  simp only [Nat.add_mul,Nat.one_mul] at time reads entries storage
  exact paid.leave ⟨⟨clear,by omega,by omega,cancel⟩,by omega,by omega⟩

/-- These three local estimates suffice even before it is known whether
the resolver will finish. The next stage is charged only if the previous
stage left its share. -/
structure Prices : Prop where
  settlement : ∀ {o : Opening} (q : Settled o), Quarter o o.s.meter q.a
  signatures : ∀ {o : Opening} (q : Picked o), Share o q.a 2 → Quarter o q.a q.b
  rewrite : ∀ {o : Opening} (q : Edited o), Share o q.b 1 → Quarter o q.b q.clock

theorem Prices.first (h : Prices) (q : Settled o) : Share o q.a 2 :=
  (h.settlement q).left o.share

theorem Prices.second (h : Prices) (q : Picked o) : Share o q.b 1 := by
  have room := h.first q.toSettled
  exact (h.signatures q room).left room

theorem Prices.last (h : Prices) (q : Edited o) :
    Room q.clock (work o.p.worksheet) (lookups o.p.worksheet) := by
  have room := h.second q.toPicked
  have last : Share o q.clock 0 := (h.rewrite q room).left room
  simpa only [Nat.zero_mul,Nat.zero_add] using last.toRoom

/-- The same estimates reserve the two subsequent walks. This proof
uses the original domain of the exposure contract. -/
theorem source_sheet_reserve_of (h : Prices) : ResolutionReserve := by
  intro t p g l x row c entry m s start r run post
  let o : Opening := ⟨t,p,g,l,x,row,c,m,s,entry,start⟩
  obtain ⟨_,a,b,path⟩ := meter_stages start run post.complete post.clear
  obtain ⟨layers,empty,map,detected,picked,settle,extendMap,detect,choose,applyStep⟩ := path.calls
  let q : Edited o := ⟨⟨⟨⟨r.scopes,r.facts,layers,a,settle⟩,empty,map,detected,extendMap,detect⟩,
    picked,r.selection,b,choose⟩,r.rewrites,r.program,r.map,r.meter,applyStep⟩
  have room : Room r.meter (work p.worksheet) (lookups p.worksheet) := h.last q
  obtain ⟨_,_,time,reads,_⟩ := limits entry start run post.complete post.clear
  rw [←time,←reads]
  refine ⟨room.time,fun need => ?_⟩
  have enough := room.reads
  omega

end RustM4.Sheet.SourceSheetResolution
