import Proofs.Sources

/-!
The observer reads exactly the sources selected by the Rust plan. The
continuation is supplied by the theorem statement. It is not Rust code.
-/

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern NeedSource NeedChannels NeedBindState Ident
  needLevelSources needAcceptsCardinality bindNeedLevel bindNeedSources)

private theorem word_bound (n : Usize) : n.val ≤ Usize.max := by
  simp only [Usize.max, Usize.numBits]
  exact Nat.le_sub_one_of_lt n.hBounds

theorem accepted_plan (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (hv : Valid ps) (n : Usize) (mode : CallContext)
    (ha : needAcceptsCardinality ps n.val = true) :
    ∃ p, plan_level s n mode = .ok (.Ok (.Accepted p)) ∧ Allocates p ps n.val := by
  obtain ⟨d, hr, hd⟩ := plan_valid s ps hs hv n mode
  rw [Decides.eq_def, ite_eq_left ha] at hd
  obtain ⟨p, rfl, hp⟩ := hd
  exact ⟨p, hr, hp⟩

/-- One plan handles every index of an accepted supply, even when no list
of that length could be materialized on the host. -/
theorem allocation (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (hv : Valid ps) (n : Usize) (mode : CallContext)
    (ha : needAcceptsCardinality ps n.val = true) :
    ∃ p, plan_level s n mode = .ok (.Ok (.Accepted p)) ∧
      ∀ i : Usize, if i.val < ps.length then
        ∃ src, Plan.source p i = .ok (some src) ∧ Located ps n.val i.val src
      else Plan.source p i = .ok none := by
  obtain ⟨p, hr, hp⟩ := accepted_plan s ps hs hv n mode ha
  refine ⟨p, hr, ?_⟩
  intro i
  split
  next hi => exact source_at hp (word_bound n) i hi
  next hi => exact outside p i (by rw [hp.positions]; omega)

def withSources {α β : Type} (cells : List α) (k : List (NeedSource α) → β)
    (p : Plan) : Result β := do
  let sources ← observe p cells
  .ok (k sources)

/-- The only supply assumption is agreement on the formed list's length. -/
theorem gate_and_sources {m : Type → Type} [Monad m] [MonadExceptOf KatLang.Error m]
    {α β : Type} (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (hv : Valid ps) (n : Usize) (mode : CallContext)
    (cells : List α) (hn : n.val = cells.length) (k : List (NeedSource α) → m (Option β)) :
    ∃ d, plan_level s n mode = .ok (.Ok d) ∧ interpret d (withSources cells k) =
      .ok (KatLang.NeedBinder.cardinalityGate ps cells.length (family mode) (k (needLevelSources ps cells))) := by
  obtain ⟨d, hr, hd⟩ := plan_valid s ps hs hv n mode
  rw [hn] at hd
  refine ⟨d, hr, gate_eq hd _ _ ?_⟩
  intro p hp
  have hb : cells.length ≤ Usize.max := hn ▸ word_bound n
  simp [withSources, (level_sources cells hp hb).1]

/-- Production specialization. The continuation, including all cell effects
and recursive binding, is precisely the live KatLang continuation. -/
theorem bind_level (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (hv : Valid ps) (n : Usize) (mode : CallContext)
    (cells : List Nat) (hn : n.val = cells.length)
    (channels : NeedChannels) (repeated : List Ident) (bound : NeedBindState) :
    ∃ d, plan_level s n mode = .ok (.Ok d) ∧
      interpret d (withSources cells (fun sources =>
        bindNeedSources channels ps sources repeated bound (family mode))) =
      .ok (bindNeedLevel channels ps cells repeated bound (family mode)) := by
  rw [KatLang.BinderCore.bindNeedLevel_eq]
  exact gate_and_sources s ps hs hv n mode cells hn _

end RustBinder
