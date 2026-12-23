import Relations.Level

namespace RustBinder

open Aeneas.Std
open katlang_kernel.binder
open KatLang (NeedPattern needMinimumSuppliedSlots)

/-- Strong enough to rewrite the next step of an extracted program.
A failed or divergent computation cannot meet the total WP. -/
theorem total {α : Type} {run : Result α} {post : α → Prop}
    (h : WP.spec run post) : ∃ x, run = .ok x ∧ post x := by
  cases run with
  | ret x => exact ⟨x, rfl, (WP.spec_ok x).mp h⟩
  | div => simp at h
  | vis => simp at h

theorem none_fixed {ps : List NeedPattern} (h : ps.findIdx? NeedPattern.isCollecting = none) :
    (ps.filter NeedPattern.isCollecting).length = 0 := by
  have hn := List.findIdx?_eq_none_iff.mp h
  have hnil : ps.filter NeedPattern.isCollecting = [] :=
    List.filter_eq_nil_iff.mpr fun p hp => by simp [hn p hp]
  rw [hnil]
  rfl

theorem some_collects {ps : List NeedPattern} {c : Nat}
    (h : ps.findIdx? NeedPattern.isCollecting = some c) :
    c < ps.length ∧ 0 < (ps.filter NeedPattern.isCollecting).length := by
  obtain ⟨hc, hcollects, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨hc, List.length_pos_of_mem (List.mem_filter.mpr ⟨List.getElem_mem hc, hcollects⟩)⟩

private theorem next_item (s : Slice PatternKind) (seen rest : List NeedPattern)
    (p : NeedPattern) (hs : s.val = (seen ++ p :: rest).map classify) :
    core.slice.iter.IteratorSliceIter.next ⟨s, seen.length⟩ =
      .ok (some (classify p), ⟨s, seen.length + 1⟩) := by
  have hlt : seen.length < s.len.val := by simp [hs]
  unfold core.slice.iter.IteratorSliceIter.next
  simp only [hlt, ↓reduceDIte]
  have item : s.val[seen.length]'(by simp [hs]) = classify p := by
    simp [hs, List.getElem_append_right]
  let next : core.slice.iter.Iter PatternKind := ⟨s, seen.length + 1⟩
  exact congrArg (fun x => Result.ok (some x, next)) item

private theorem next_end (s : Slice PatternKind) (seen : List NeedPattern)
    (hs : s.val = seen.map classify) :
    core.slice.iter.IteratorSliceIter.next ⟨s, seen.length⟩ =
      .ok (none, ⟨s, seen.length⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, hs]

private theorem collects_iff (p : NeedPattern) :
    classify p = .Collecting ↔ p.isCollecting = true := by
  cases p with
  | bind _ b => cases b <;> simp [classify, NeedPattern.isCollecting]
  | metaRef | sequence | list | unpack | literal => simp [classify, NeedPattern.isCollecting]

/-- At the iterator cursor the fixed count and optional index describe exactly
the visited prefix. The remaining suffix decreases on both recursive branches. -/
private theorem scan (s : Slice PatternKind) (seen rest : List NeedPattern)
    (fixed : Usize) (collector : Option Usize)
    (hs : s.val = (seen ++ rest).map classify)
    (hv : Valid seen) (hm : fixed.val = needMinimumSuppliedSlots seen)
    (hc : collector.map (·.val) = seen.findIdx? NeedPattern.isCollecting) :
    Validation (seen ++ rest) (Layout.new_loop ⟨s, seen.length⟩ s fixed collector) := by
  induction rest generalizing seen fixed collector with
  | nil =>
    simp only [List.append_nil] at hs ⊢
    unfold Layout.new_loop
    rw [next_end s seen hs]
    simp only [bind_ok, Validation, ite_eq_left hv]
    exact ⟨_, rfl, hv, by simp [hs], hm, hc⟩
  | cons p rest ih =>
    unfold Layout.new_loop
    rw [next_item s seen rest p hs]
    simp only [bind_ok]
    have hs' : s.val = ((seen ++ [p]) ++ rest).map classify := by simpa using hs
    by_cases hp : p.isCollecting = true
    · rw [(collects_iff p).mpr hp]
      cases collector with
      | none =>
        have hn : seen.findIdx? NeedPattern.isCollecting = none := hc.symm
        have hzero := none_fixed hn
        have hfixed : fixed.val = seen.length := by simpa [needMinimumSuppliedSlots, hzero] using hm
        have hv' : Valid (seen ++ [p]) := by simp [Valid, List.filter_append, hp, hzero]
        have hm' : fixed.val = needMinimumSuppliedSlots (seen ++ [p]) := by
          simp [needMinimumSuppliedSlots, List.filter_append, hp, hzero, hfixed]
        have hc' : (some fixed).map (·.val) = (seen ++ [p]).findIdx? NeedPattern.isCollecting := by
          simp [hn, hp, hfixed]
        simpa using ih (seen ++ [p]) fixed (some fixed) hs' hv' hm' hc'
      | some c =>
        have hn : seen.findIdx? NeedPattern.isCollecting = some c.val := hc.symm
        have hpos := (some_collects hn).2
        have invalid : ¬ Valid (seen ++ p :: rest) := by
          simp only [Valid, List.filter_append, List.filter_cons, hp, ↓reduceIte,
            List.length_append, List.length_cons]
          omega
        simp only [Validation, ite_eq_right invalid]
        rfl
    · have hp' : p.isCollecting = false := Bool.eq_false_iff.mpr hp
      have bound : fixed.val + (1#usize).val ≤ Usize.max := by
        have hlen := s.property
        rw [hs, List.length_map, List.length_append, List.length_cons] at hlen
        unfold needMinimumSuppliedSlots at hm
        have hone : (1#usize).val = 1 := by simp
        omega
      obtain ⟨next, hadd, hval⟩ := total (Usize.add_spec (x := fixed) (y := 1#usize) bound)
      have hv' : Valid (seen ++ [p]) := by simpa [Valid, List.filter_append, hp'] using hv
      have hm' : next.val = needMinimumSuppliedSlots (seen ++ [p]) := by
        have hle := List.length_filter_le NeedPattern.isCollecting seen
        simp [needMinimumSuppliedSlots, List.filter_append, hp'] at hm hval ⊢
        omega
      have hc' : collector.map (·.val) = (seen ++ [p]).findIdx? NeedPattern.isCollecting := by
        simp [hp', hc]
      have hnext := ih (seen ++ [p]) next collector hs' hv' hm' hc'
      have hn := mt (collects_iff p).mp hp
      cases he : classify p <;> first
        | exact False.elim (hn he)
        | simpa only [hadd, bind_ok, List.append_assoc, List.singleton_append,
            List.length_append, List.length_singleton] using! hnext

/-- The scan is total including on levels with two or more collectors. -/
theorem validate (s : Slice PatternKind) (ps : List NeedPattern)
    (hs : s.val = ps.map classify) : Validation ps (Layout.new s) := by
  unfold Layout.new
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  exact scan s [] ps 0#usize none hs (by simp [Valid]) (by simp [needMinimumSuppliedSlots]) rfl

/-- The input relation covers every tag slice, including malformed ones. -/
theorem every_slice (s : Slice PatternKind) :
    ∃ ps, s.val = ps.map classify ∧ Validation ps (Layout.new s) := by
  let head : PatternKind → NeedPattern
    | .Normal => .bind "_" false
    | .Collecting => .bind "_" true
    | .Meta => .metaRef "_"
    | .Sequence => .sequence []
    | .List => .list []
    | .Unpack => .unpack []
    | .Literal => .literal (.litBool false)
  have he : classify ∘ head = id := by funext p; cases p <;> rfl
  have hs : s.val = (s.val.map head).map classify := by rw [List.map_map, he, List.map_id]
  exact ⟨_, hs, validate _ _ hs⟩

end RustBinder
