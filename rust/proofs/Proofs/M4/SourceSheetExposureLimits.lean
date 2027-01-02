import Proofs.M4.SourceSheetExposureAllowance
import Proofs.M4.SourceSheetExposureHistory

/-! Policy and counters of the meter returned by the real resolution.
A clear meter need not have room for even one more unit. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {m t u : budget.Meter}

private theorem fits {price current cap : Usize} (before : current.val ≤ cap.val)
    (test : ¬ price > core.num.Usize.saturating_sub cap current) :
    (core.num.Usize.saturating_add current price).val ≤ cap.val ∧
      current.val ≤ (core.num.Usize.saturating_add current price).val := by
  simp only [UScalar.lt_equiv,RustM3.sub_val] at test
  have large : cap.val ≤ Usize.max := by scalar_tac
  rw [RustM3.add_val _ _ (by omega)]
  omega

theorem History.cost (path : History m t) (h : Within m) :
    Within t ∧ m.work.val ≤ t.work.val ∧ m.reads.val ≤ t.reads.val := by
  induction path with
  | refl => exact ⟨h,le_rfl,le_rfl⟩
  | trans _ _ left right =>
    obtain ⟨ready,a,b⟩ := left h
    obtain ⟨ok,c,d⟩ := right ready
    exact ⟨ok,a.trans c,b.trans d⟩
  | stop run =>
    rw [budget.Meter.stop] at run
    split at run <;> cases Result.ok_injective run <;>
      exact ⟨⟨h.cancel,h.time,h.reads⟩,le_rfl,le_rfl⟩
  | allocate run | record run =>
    simp only [budget.Meter.allocate,budget.Meter.record,lift,bind_ok,budget.Meter.stop] at run
    split_ifs at run <;> simp only [bind_ok] at run <;>
      cases Result.ok_injective run <;> exact ⟨⟨h.cancel,h.time,h.reads⟩,le_rfl,le_rfl⟩
  | spend run =>
    simp only [budget.Meter.spend,lift,bind_ok,budget.Meter.stop,h.cancel] at run
    split at run
    · split at run <;> rw [bind_ok] at run <;> cases Result.ok_injective run <;>
        exact ⟨⟨by first | rfl | exact h.cancel,h.time,h.reads⟩,le_rfl,le_rfl⟩
    next test =>
      rw [bind_ok] at run
      cases Result.ok_injective run
      exact ⟨⟨rfl,(fits h.time test).1,h.reads⟩,(fits h.time test).2,le_rfl⟩
  | read run =>
    simp only [budget.Meter.read,lift,bind_ok,budget.Meter.stop] at run
    split at run
    · split at run <;> rw [bind_ok] at run <;> cases Result.ok_injective run <;>
        exact ⟨⟨h.cancel,h.time,h.reads⟩,le_rfl,le_rfl⟩
    next test =>
      rw [bind_ok] at run
      cases Result.ok_injective run
      exact ⟨⟨h.cancel,h.time,(fits h.reads test).1⟩,le_rfl,(fits h.reads test).2⟩

theorem History.within (path : History m t) (h : Within m) : Within t := (path.cost h).1

private theorem fresh {c} (call : signature.Selection.empty = .ok c) : c.finished = false := by
  rw [signature.Selection.empty] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

variable {l : Loaded} {s r : Analysis}

/-- The actual arguments between the three metered passes. The middle
meter already gives the final lookup counter. -/
structure StagesOf (s r : Analysis) (settled chosen : budget.Meter) : Prop where
  calls : ∃ layers empty map detected picked,
    «structure».settle s.program s.scopes s.facts s.deferred.layers s.meter =
      .ok (r.scopes,r.facts,layers,settled) ∧
    overlay.Map.extend s.map s.program = .ok empty ∧
    overlay.Map.detect empty s.program r.facts r.scopes = .ok (map,detected) ∧
    signature.complete detected r.scopes r.facts map s.selection settled =
      .ok (picked,r.selection,chosen) ∧
    rewrite.apply picked map r.scopes r.facts r.selection chosen =
      .ok (r.rewrites,r.program,r.map,r.meter)
  first : History s.meter settled
  second : History settled chosen
  last : Edit chosen r.meter

theorem meter_stages (start : Started l m s) (run : resolve s l.root = .ok r)
    (complete : r.rewrites.complete = true) (clean : r.meter.failure = none) :
    Applied.Resolution s r ∧ ∃ t u, StagesOf s r t u := by
  obtain ⟨⟨trace,_⟩,_,_,_,_,_,_,_,settle,extend,detect,choose,apply_⟩ :=
    Applied.rewrite_route run (fresh start.fields.choices) complete clean
  exact ⟨trace,_,_,⟨_,_,_,_,_,settle,extend,detect,choose,apply_⟩,
    (Through.structure_settle ..).run _ settle,(Through.signature_complete ..).run _ choose,
    (Finish.rewrite_apply ..).run _ apply_⟩

/-- On a clear return, detection and reporting preserve the meter
that passes through settlement, selection and rewriting. -/
theorem resolution (start : Started l m s) (run : resolve s l.root = .ok r)
    (complete : r.rewrites.complete = true) (clean : r.meter.failure = none) :
    Applied.Resolution s r ∧ History m r.meter ∧ Configured.SourceScheduledReadings.Aged m r.meter := by
  obtain ⟨trace,_,_,h⟩ := meter_stages start run complete clean
  obtain ⟨_,_,_,_,_,settle,_,_,choose,apply_⟩ := h.calls
  rw [← start.fields.clock]
  open Configured.SourceScheduledReadings in
    exact ⟨trace,h.first.trans (h.second.trans h.last.path),
      Aged.trans ((Limit.structure_settle ..).run _ settle)
        (.trans ((Limit.signature_complete ..).run _ choose) ((Limit.rewrite_apply ..).run _ apply_))⟩

variable {text : Text} {p : Parsed} {g : graph.Graph} {x : graph.Algorithm}
  {row : graph.Node} {c : Option Cast}

/-- Both limits are still those of the opening. Cancellation cannot
occur, and only the consumption of these limits remains to be bounded. -/
theorem limits (entry : Entered text p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) (complete : r.rewrites.complete = true) (clean : r.meter.failure = none) :
    r.meter.failure = none ∧ Within r.meter ∧
    r.meter.max_work = m.max_work ∧ r.meter.max_reads = m.max_reads ∧
    128 * work p.worksheet ≤ m.max_work.val ∧ 65536 * lookups p.worksheet ≤ m.max_reads.val := by
  obtain ⟨trace,path,fixed⟩ := resolution start run complete clean
  obtain ⟨_,_,room⟩ := allowance entry start
  have zero := room.less (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨trace.clear,path.within ⟨zero.cancel,zero.time,zero.reads⟩,fixed.work,fixed.reads,
    le_trans (Nat.le_add_left _ _) room.time,le_trans (Nat.le_add_left _ _) room.reads⟩

end RustM4.Sheet.SourceSheetExposure
