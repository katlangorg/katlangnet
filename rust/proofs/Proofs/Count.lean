import Proofs.Layout

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern CallableParameter CallableSignature ParameterPattern
  needMinimumSuppliedSlots needAcceptsCardinality)

private theorem capture_kind (p : CallableParameter) :
    classify (NeedPattern.ofParameter (.capture p)) = signatureKind p := by
  obtain ⟨_, kind⟩ := p
  cases kind <;> simp [NeedPattern.ofParameter, classify, signatureKind]

private theorem capture_collects (p : CallableParameter) :
    (NeedPattern.ofParameter (.capture p)).isCollecting = (p.kind == .collecting) := by
  obtain ⟨_, kind⟩ := p
  cases kind <;> simp [NeedPattern.ofParameter, NeedPattern.isCollecting]

private theorem signature_index (ps : List CallableParameter) (i : Nat) :
    CallableSignature.collectingIndex?.go i ps =
      (ps.findIdx? fun p => p.kind == .collecting).map (i + ·) := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨_, kind⟩ := p
    cases kind <;>
      simp [CallableSignature.collectingIndex?.go, List.findIdx?_cons, ih,
        Option.map_map, Function.comp_def, Nat.add_comm, Nat.add_left_comm]

/-- The flat and patterned views of a signature have the same classifications,
counts and collector position. In particular META contributes to the minimum. -/
theorem signature_bridge (sig : CallableSignature) :
    (signatureLevel sig).map classify = sig.parameters.map signatureKind ∧
    ((signatureLevel sig).filter NeedPattern.isCollecting).length = sig.collectingCount ∧
    needMinimumSuppliedSlots (signatureLevel sig) = sig.requiredNormalParameterCount ∧
    (signatureLevel sig).findIdx? NeedPattern.isCollecting = sig.collectingIndex? := by
  have count : ((signatureLevel sig).filter NeedPattern.isCollecting).length =
      sig.collectingCount := by
    simp [signatureLevel, CallableSignature.collectingCount, List.filter_map,
      Function.comp_def, capture_collects]
  refine ⟨?_, count, ?_, ?_⟩
  · simp [signatureLevel, Function.comp_def, capture_kind]
  · unfold needMinimumSuppliedSlots
    rw [count]
    have partition :
        sig.requiredNormalParameterCount + sig.collectingCount = sig.parameters.length := by
      unfold CallableSignature.requiredNormalParameterCount CallableSignature.collectingCount
      induction sig.parameters with
      | nil => rfl
      | cons p ps ih =>
        cases h : p.kind <;> simp [h] <;> omega
    simp only [signatureLevel, List.length_map]
    omega
  · simp [signatureLevel, CallableSignature.collectingIndex?, signature_index,
      Function.comp_def, capture_collects]

/-- Every structural head contributes one at this level. The live laws connect
that minimum to signature admission even when a child itself collects. -/
theorem parameter_level (ps : List ParameterPattern)
    (h : ParameterPattern.collectingCaptureCountAtCurrentLevel ps ≤ 1) :
    Valid (ps.map NeedPattern.ofParameter) ∧
    needMinimumSuppliedSlots (ps.map NeedPattern.ofParameter) =
      ParameterPattern.minimumSuppliedSlots ps := by
  have hm := binder_minimum_is_the_signature_minimum ps h
  refine ⟨?_, hm⟩
  have hf := List.length_filter_le NeedPattern.isCollecting (ps.map NeedPattern.ofParameter)
  unfold needMinimumSuppliedSlots ParameterPattern.minimumSuppliedSlots at hm
  rw [List.length_map] at hm hf
  unfold Valid
  split at hm <;> omega

theorem fixed_gate {ps : List NeedPattern} (hn : ps.findIdx? NeedPattern.isCollecting = none)
    (n : Nat) : needAcceptsCardinality ps n = (n == ps.length) := by
  unfold needAcceptsCardinality
  rw [← List.findIdx?_isSome, hn]
  apply Bool.eq_iff_iff.mpr
  simp [needMinimumSuppliedSlots, none_fixed hn]
  omega

theorem collecting_gate {ps : List NeedPattern} {c : Nat}
    (hc : ps.findIdx? NeedPattern.isCollecting = some c) (n : Nat) :
    needAcceptsCardinality ps n = decide (n ≥ needMinimumSuppliedSlots ps) := by
  unfold needAcceptsCardinality
  rw [← List.findIdx?_isSome, hc]
  simp

/-- All supplied counts, without a supply allocation. -/
theorem accepts_eq {l : Layout} {ps : List NeedPattern} (hl : Describes l ps) (n : Usize) :
    Layout.accepts l n = .ok (needAcceptsCardinality ps n.val) := by
  have hidx := hl.collector.symm
  unfold Layout.accepts
  cases hc : l.collector with
  | none =>
    rw [hc] at hidx
    have hn : ps.findIdx? NeedPattern.isCollecting = none := hidx
    rw [fixed_gate hn]
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp [UScalar.eq_equiv, hl.minimum, needMinimumSuppliedSlots, none_fixed hn]
  | some c =>
    rw [hc] at hidx
    have hs : ps.findIdx? NeedPattern.isCollecting = some c.val := hidx
    rw [collecting_gate hs]
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp [hl.minimum]

/-- Construction establishes the preconditions of both public count queries,
including on levels containing literals or structural heads. -/
theorem level_count (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) (hv : Valid ps) (n : Usize) :
    ∃ l, Layout.new s = .ok (.Ok l) ∧ Layout.minimum l = .ok l.fixed ∧
      l.fixed.val = needMinimumSuppliedSlots ps ∧
      Layout.accepts l n = .ok (needAcceptsCardinality ps n.val) := by
  have h := validate s ps hs
  rw [Validation, ite_eq_left hv] at h
  obtain ⟨l, hnew, hl⟩ := h
  exact ⟨l, hnew, rfl, hl.minimum, accepts_eq hl n⟩

theorem signature_gate (sig : CallableSignature) (n : Nat) :
    needAcceptsCardinality (signatureLevel sig) n = sig.acceptsItemCount n := by
  obtain ⟨_, _, hm, hidx⟩ := signature_bridge sig
  unfold CallableSignature.acceptsItemCount
  rw [← hidx]
  cases hc : (signatureLevel sig).findIdx? NeedPattern.isCollecting with
  | none => simpa [signatureLevel] using fixed_gate hc n
  | some c => simpa [hm] using collecting_gate hc n

/-- The selected Rust functions, including validation, implement §9.5 on
the counting domain of a flat callable signature. Names are unrestricted. -/
theorem signature_count (s : Slice PatternKind) (sig : CallableSignature)
    (hs : s.val = sig.parameters.map signatureKind) (valid : sig.hasAtMostOneCollecting)
    (n : Usize) :
    ∃ l, Layout.new s = .ok (.Ok l) ∧ Layout.minimum l = .ok l.fixed ∧
      l.fixed.val = sig.requiredNormalParameterCount ∧
      Layout.accepts l n = .ok (sig.acceptsItemCount n.val) := by
  obtain ⟨tags, count, hm, _⟩ := signature_bridge sig
  have hv : Valid (signatureLevel sig) := by
    unfold Valid
    rw [count]
    exact of_decide_eq_true valid
  obtain ⟨l, hnew, hmin, hfixed, hgate⟩ := level_count s _ (hs.trans tags.symm) hv n
  exact ⟨l, hnew, hmin, hfixed.trans hm, by rw [hgate, signature_gate]⟩

/-- An admitted structural parameter level uses the same scan. -/
theorem parameter_count (s : Slice PatternKind) (ps : List ParameterPattern)
    (hs : s.val = (ps.map NeedPattern.ofParameter).map classify)
    (valid : ParameterPattern.signatureViolation? ps = none) (n : Usize) :
    ∃ l, Layout.new s = .ok (.Ok l) ∧ Layout.minimum l = .ok l.fixed ∧
      l.fixed.val = ParameterPattern.minimumSuppliedSlots ps ∧
      Layout.accepts l n = .ok (needAcceptsCardinality (ps.map NeedPattern.ofParameter) n.val) := by
  obtain ⟨hv, hm⟩ := parameter_level ps (valid_signature_has_at_most_one_top_level_collector ps valid)
  obtain ⟨l, hnew, hmin, hfixed, hgate⟩ := level_count s _ hs hv n
  exact ⟨l, hnew, hmin, hfixed.trans hm, hgate⟩

end RustBinder
