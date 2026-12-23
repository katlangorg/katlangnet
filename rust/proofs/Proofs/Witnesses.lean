import Proofs.Composition

/-! Closed witnesses at the tag boundary. No source parsing or cell demand. -/

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern ParameterPattern Pattern needClauseHead needAcceptsCardinality
  needLevelSources NeedSource)

/-- Only the outer sequence of a clause head supplies the level. Structural
children are still single tags regardless of their arity or collectors. -/
theorem structural_heads (ps : List ParameterPattern) (cs : List Pattern) :
    classify (NeedPattern.ofParameter (.sequenceValue ps)) = .Sequence ∧
    classify (NeedPattern.ofParameter (.listValue ps)) = .List ∧
    classify (NeedPattern.ofParameter (.unpacking ps)) = .Unpack ∧
    (needClauseHead (.sequenceValue cs)).map classify = cs.map (classify ∘ NeedPattern.ofClause) ∧
    (needClauseHead (.sequenceValue [.listValue cs, .sequenceValue cs, .litBool true])).map classify =
      [.List, .Sequence, .Literal] := by
  simp [classify, NeedPattern.ofParameter, needClauseHead, NeedPattern.ofClause]

private def middleHead : List NeedPattern :=
  [.bind "first" false, .bind "middle" true, .bind "last" false]

private def middleTags : Slice PatternKind :=
  Slice.from [.Normal, .Collecting, .Normal] (by scalar_tac)

/-- The two successful calls of collecting-minimum-arity, with cells named by
their positions starting at one. -/
theorem collecting_minimum_arity :
    (∃ p, plan_level middleTags 2#usize .Ordinary = .ok (.Ok (.Accepted p)) ∧
      observe p [1, 2] = .ok [.cell 1, .collector [], .cell 2]) ∧
    (∃ p, plan_level middleTags 3#usize .Ordinary = .ok (.Ok (.Accepted p)) ∧
      observe p [1, 2, 3] = .ok [.cell 1, .collector [2], .cell 3]) := by
  have tags : middleTags.val = middleHead.map classify := by simp [middleTags, middleHead, classify]
  constructor
  · obtain ⟨p, hr, hp⟩ := accepted_plan middleTags middleHead tags (by decide)
      2#usize .Ordinary (by simp; decide)
    have hlen : (2#usize).val = [1, 2].length := by simp
    rw [hlen] at hp
    exact ⟨p, hr, (level_sources [1, 2] hp (by scalar_tac)).1⟩
  · obtain ⟨p, hr, hp⟩ := accepted_plan middleTags middleHead tags (by decide)
      3#usize .Ordinary (by simp; decide)
    have hlen : (3#usize).val = [1, 2, 3].length := by simp
    rw [hlen] at hp
    exact ⟨p, hr, (level_sources [1, 2, 3] hp (by scalar_tac)).1⟩

/-- A fixed position and an empty supply distinguish both rejection tags.
The cause of an empty supply is outside this operation. -/
theorem zero_rejections :
    let tags := Slice.from [PatternKind.Normal] (by scalar_tac)
    plan_level tags 0#usize .Ordinary = .ok (.Ok (.ArityMismatch 1#usize 0#usize)) ∧
    plan_level tags 0#usize .FamilyAttempt = .ok (.Ok .NoMatch) := by
  let ps : List NeedPattern := [.bind "x" false]
  let tags := Slice.from [PatternKind.Normal] (by scalar_tac)
  have hs : tags.val = ps.map classify := by simp [tags, ps, classify]
  have ha : needAcceptsCardinality ps (0#usize).val = false := by simp [ps]; decide
  constructor
  · obtain ⟨d, hr, hd⟩ := plan_valid tags ps hs (by unfold ps; decide) 0#usize .Ordinary
    simp only [Decides, ha, Bool.false_eq_true, ↓reduceIte] at hd
    obtain ⟨lo, actual, rfl, hlo, hactual⟩ := hd
    have low : lo = 1#usize := UScalar.eq_of_val_eq (by rw [hlo]; simp [ps]; decide)
    rw [low, UScalar.eq_of_val_eq hactual] at hr
    exact hr
  · obtain ⟨d, hr, hd⟩ := plan_valid tags ps hs (by unfold ps; decide) 0#usize .FamilyAttempt
    simp only [Decides, ha, Bool.false_eq_true, ↓reduceIte] at hd
    change d = .NoMatch at hd
    exact hd ▸ hr

theorem invalid_layout (n : Usize) (mode : CallContext) :
    plan_level (Slice.from [.Collecting, .Collecting] (by scalar_tac)) n mode =
      .ok (.Err .MultipleCollectors) := by
  let ps : List NeedPattern := [.bind "a" true, .bind "b" true]
  have h := plan_checked (Slice.from [.Collecting, .Collecting] (by scalar_tac)) ps
    (by simp [ps, classify]) n mode
  rw [ite_eq_right (show ¬ Valid ps from by unfold ps; decide)] at h
  exact h

/-- The plan remains meaningful at both zero and the maximum machine count.
No list of supplied cells is needed for this statement. -/
theorem lone_collector (n : Usize) :
    ∃ p, plan_level (Slice.from [.Collecting] (by scalar_tac)) n .Ordinary =
        .ok (.Ok (.Accepted p)) ∧ Plan.source p 0#usize = .ok (some (.Collector 0#usize n)) := by
  let ps : List NeedPattern := [.bind "xs" true]
  have zero : KatLang.needMinimumSuppliedSlots ps = 0 := by unfold ps; decide
  have index : ps.findIdx? NeedPattern.isCollecting = some 0 := by unfold ps; decide
  obtain ⟨p, hr, h⟩ := allocation (Slice.from [.Collecting] (by scalar_tac)) ps
    (by simp [ps, classify]) (by unfold ps; decide) n .Ordinary
    (by rw [collecting_gate index]; simp [zero])
  refine ⟨p, hr, ?_⟩
  specialize h 0#usize
  rw [ite_eq_left (by simp [ps])] at h
  obtain ⟨src, hsrc, hloc⟩ := h
  cases src with
  | Cell j => simp [Located, ps, NeedPattern.isCollecting] at hloc
  | Collector first past =>
    obtain ⟨_, hfirst, hpast, _, _⟩ := hloc
    have hp : past = n := UScalar.eq_of_val_eq (by simpa [ps] using hpast)
    rw [UScalar.eq_of_val_eq hfirst, hp] at hsrc
    exact hsrc

end RustBinder
