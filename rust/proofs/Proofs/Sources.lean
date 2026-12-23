import Proofs.Gate
import Relations.Sources

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern NeedSource needMinimumSuppliedSlots needAcceptsCardinality
  needSourceAt needLevelSources)

private theorem around {p : Plan} {ps : List NeedPattern} {n c : Nat}
    (hp : Allocates p ps n) (hc : ps.findIdx? NeedPattern.isCollecting = some c) :
    c < ps.length ∧ ps.length ≤ n + 1 ∧ p.width.val = n + 1 - ps.length := by
  obtain ⟨hlt, hpos⟩ := some_collects hc
  have hvalid := hp.valid
  have hmin : n ≥ needMinimumSuppliedSlots ps :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hp.accepted).1
  have hw := hp.width
  unfold Valid at hvalid
  unfold needMinimumSuppliedSlots at hw hmin
  omega

private theorem fixed_length {p : Plan} {ps : List NeedPattern} {n : Nat}
    (hp : Allocates p ps n) (hc : ps.findIdx? NeedPattern.isCollecting = none) :
    n = ps.length := by
  have ha := hp.accepted
  rw [fixed_gate hc] at ha
  exact eq_of_beq ha

theorem outside (p : Plan) (i : Usize) (h : p.positions.val ≤ i.val) :
    Plan.source p i = .ok none := by
  simp [Plan.source, h]

/-- Every arithmetic operation reachable from an accepted plan is in range. -/
theorem source_at {p : Plan} {ps : List NeedPattern} {n : Nat}
    (hp : Allocates p ps n) (hn : n ≤ Usize.max) (i : Usize) (hi : i.val < ps.length) :
    ∃ src, Plan.source p i = .ok (some src) ∧ Located ps n i.val src := by
  have hin : ¬ i.val ≥ p.positions.val := by rw [hp.positions]; omega
  have idx := hp.collector.symm
  cases hc : p.collector with
  | none =>
    rw [hc] at idx
    have hnone : ps.findIdx? NeedPattern.isCollecting = none := idx
    refine ⟨.Cell i, by simp [Plan.source, hin, hc], ?_⟩
    simp [Located, hnone, fixed_length hp hnone, hi]
  | some c =>
    rw [hc] at idx
    have hsome : ps.findIdx? NeedPattern.isCollecting = some c.val := idx
    obtain ⟨hpos, _, hw⟩ := around hp hsome
    rcases lt_trichotomy i.val c.val with hlt | heq | hgt
    · have hne : i.val ≠ c.val := by omega
      have hng : ¬ c.val < i.val := by omega
      refine ⟨.Cell i, by simp [Plan.source, hin, hc, hne, hng], ?_⟩
      simp [Located, hsome, hlt]
      omega
    · have eq := UScalar.eq_of_val_eq heq
      subst i
      have hend : c.val + p.width.val ≤ n := by omega
      obtain ⟨past, hadd, hv⟩ := total (Usize.add_spec (x := c) (y := p.width) (hend.trans hn))
      refine ⟨.Collector c past, by simp [Plan.source, hin, hc, hadd], ?_⟩
      simp [Located, hsome, hv, hw]
      omega
    · have hne : i.val ≠ c.val := by omega
      have hone : (1#usize).val = 1 := by simp
      obtain ⟨prev, hsub, hprev, _⟩ :=
        total (Usize.sub_spec (x := i) (y := 1#usize) (by omega))
      have hlast : prev.val + p.width.val < n := by omega
      obtain ⟨j, hadd, hj⟩ :=
        total (Usize.add_spec (x := prev) (y := p.width) (by omega))
      refine ⟨.Cell j, by simp [Plan.source, hin, hc, hne, hgt, hsub, hadd], ?_⟩
      simp [Located, hsome, hgt]
      omega

/-- At each in-bounds position the selected source denotes exactly the live
binder's source. No value equality on cells is required. -/
theorem source_agrees {α : Type} {ps : List NeedPattern} {i : Nat} {src : Source}
    (cells : List α) (hs : Located ps cells.length i src) :
    readSource cells src =
      needSourceAt (ps.findIdx? NeedPattern.isCollecting) (cells.length + 1 - ps.length) cells i := by
  cases src with
  | Cell j =>
    obtain ⟨_, h⟩ := hs
    cases hc : ps.findIdx? NeedPattern.isCollecting with
    | none =>
      rw [hc] at h
      change j.val = i at h
      simp [readSource, needSourceAt, h]
      cases cells[i]? <;> rfl
    | some c =>
      rw [hc] at h
      rcases h with ⟨hlt, heq⟩ | ⟨hgt, heq⟩
      · simp [readSource, needSourceAt, heq, ne_of_gt hlt, Nat.not_lt_of_ge hlt.le]
        cases cells[i]? <;> rfl
      · simp [readSource, needSourceAt, heq, ne_of_lt hgt, hgt]
        cases cells[i + (cells.length + 1 - ps.length) - 1]? <;> rfl
  | Collector first past =>
    obtain ⟨hidx, hfirst, hpast, _, _⟩ := hs
    simp [readSource, needSourceAt, hidx, hfirst, hpast]

private theorem observe_list {α : Type} {ps : List NeedPattern} {p : Plan} (cells : List α)
    (hp : Allocates p ps cells.length) (hn : cells.length ≤ Usize.max)
    (indices : List Nat) (h : ∀ i ∈ indices, i < ps.length) :
    indices.mapM (observeAt p cells) =
      .ok (indices.map (needSourceAt (ps.findIdx? NeedPattern.isCollecting)
        (cells.length + 1 - ps.length) cells)) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    have hi := h i (List.mem_cons_self ..)
    have hfit : i < 2 ^ UScalarTy.Usize.numBits :=
      lt_trans (hp.positions.symm ▸ hi) p.positions.hBounds
    obtain ⟨src, hsrc, hloc⟩ := source_at hp hn (Usize.ofNatCore i hfit) (by simpa using hi)
    rw [Usize.ofNatCore_val_eq] at hloc
    have tail := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [List.mapM_cons, tail]
    have hplatform : i < 2 ^ System.Platform.numBits := hfit
    simp [observeAt, hplatform, hsrc, source_agrees cells hloc, bind_tc_eq, pure_tc_eq]

/-- Read the compact plan in order. All cells are covered exactly once, with
no missing positions, including when a collector takes an empty range. -/
theorem level_sources {α : Type} {ps : List NeedPattern} {p : Plan} (cells : List α)
    (hp : Allocates p ps cells.length) (hn : cells.length ≤ Usize.max) :
    observe p cells = .ok (needLevelSources ps cells) ∧
    Ordered ps cells (needLevelSources ps cells) ∧
    (needLevelSources ps cells).flatMap NeedSource.items = cells ∧
    NeedSource.missing ∉ needLevelSources ps cells := by
  refine ⟨?_, ?_, need_level_sources_conserve_the_supply ps cells hp.valid hp.accepted⟩
  · rw [observe, hp.positions]
    exact observe_list cells hp hn _ (fun _ hi => List.mem_range.mp hi)
  · unfold Ordered
    cases hc : ps.findIdx? NeedPattern.isCollecting with
    | none => exact need_level_sources_without_collector ps cells hc (fixed_length hp hc)
    | some c => exact need_level_sources_around_the_collector ps cells c hc (around hp hc).2.1

end RustBinder
