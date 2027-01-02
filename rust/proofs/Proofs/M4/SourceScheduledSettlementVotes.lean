import Proofs.M4.SourceScheduledSettlementSites

/-! Every plain read of a body votes for one name. The table of votes holds
at most one entry for every read, and each counter is bounded by the marks
that were added so far. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {d : Nat}

/-- Votes over at most `m` reads whose marks count at most `a` and `b`. -/
structure Tally (g : graph.Graph) (v : «structure».inputs.Votes) (m a b : Nat) : Prop where
  index : Aligned v.index
  keys : ∀ x ∈ v.index.entries.val, x.val < v.values.val.length
  size : v.index.entries.val.length ≤ m
  values : v.values.val.length ≤ m
  order : v.order.val.length ≤ m
  original : v.original.val.length ≤ m
  listed : ∀ x ∈ v.order.val, x.val < v.values.val.length
  marks : ∀ x ∈ v.values.val, x.left.val ≤ a ∧ x.right.val ≤ b
  first : ∀ x ∈ v.values.val, ∀ y, x.first = some y → y.first.val < g.nodes.val.length

variable {v : «structure».inputs.Votes} {m a b a' b' : Nat} {key : Usize}

theorem Tally.weaken {m' : Nat} (h : Tally g v m a b) (count : m ≤ m') (one : a ≤ a')
    (two : b ≤ b') : Tally g v m' a' b' := by
  obtain ⟨index,keys,size,values,order,original,listed,marks,first⟩ := h
  exact ⟨index,keys,by omega,by omega,by omega,by omega,listed,
    fun x hit => ⟨(marks x hit).1.trans one,(marks x hit).2.trans two⟩,first⟩

theorem Tally.write {x : «structure».inputs.Vote} (h : Tally g v m a b) (one : a ≤ a')
    (two : b ≤ b') (left : x.left.val ≤ a') (right : x.right.val ≤ b')
    (first : ∀ y, x.first = some y → y.first.val < g.nodes.val.length) :
    Tally g {v with values := RustM3.write v.values key x} m a' b' := by
  have wide := h.weaken (m' := m) le_rfl one two
  refine ⟨h.index,?_,h.size,?_,h.order,h.original,?_,?_,?_⟩
  · simpa [RustM3.write_val] using h.keys
  · simpa [RustM3.write_val] using h.values
  · simpa [RustM3.write_val] using h.listed
  all_goals
    intro y hit
    simp only [RustM3.write_val] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
  · exact wide.marks y old
  · exact ⟨left,right⟩
  · exact wide.first y old
  · exact first

theorem vote_runs (low : key.val < v.values.val.length) :
    «structure».inputs.Votes.vote v key ⦃ x => v.values.val[key.val]? = some x ⦄ := by
  have read := List.getElem?_eq_getElem low
  exact returns (by simp [«structure».inputs.Votes.vote,fetch,deref_val,read]) read

theorem vote_edit (low : key.val < v.values.val.length) :
    «structure».inputs.Votes.edit v key ⦃ x back => v.values.val[key.val]? = some x ∧
      back = fun y => {v with values := RustM3.write v.values key y} ⦄ := by
  have read := List.getElem?_eq_getElem low
  have write : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice «structure».inputs.Vote) v.values.slice key =
        .ok (v.values.val[key.val]?,v.values.slice.set_opt key) := RustM3.update _ _
  exact returns (x := (_,fun y => {v with values := RustM3.write v.values key y}))
    (by simp [«structure».inputs.Votes.edit,lift,alloc.vec.Vec.deref_mut,write,read]; rfl)
    ⟨read,rfl⟩

theorem id_runs (h : Tally g v m a b) (word : graph.Name) (room : m < Usize.max) :
    «structure».inputs.Votes.id v word ⦃ key u => Tally g u (m+1) a b ∧
      key.val < u.values.val.length ∧ u.order = v.order ∧ u.original = v.original ⦄ := by
  unfold «structure».inputs.Votes.id
  obtain ⟨o,get,found⟩ := indexed h.index word 0#usize
  rw [get,bind_ok]
  cases o with
  | some x =>
    obtain ⟨_,_,_,_,_,hit⟩ := (found x).mp rfl
    ends ⟨h.weaken (by omega) le_rfl le_rfl,h.keys x (List.mem_of_getElem? hit),rfl,rfl⟩
  | none =>
    obtain ⟨fresh,t,put,good,_,grown⟩ :=
      Ownership.insert h.index word 0#usize (alloc.vec.Vec.len v.values) (h.size.trans_lt room)
    obtain ⟨w,push,eq⟩ := RustM2.push v.values
      (⟨word,none,false,0#u64,0#u64,0#usize⟩ : «structure».inputs.Vote)
      (h.values.trans_lt room)
    have more : ∀ x ∈ t.entries.val, x ∈ v.index.entries.val ∨ x = alloc.vec.Vec.len v.values := by
      intro x hit
      cases fresh <;> simp_all
    have count : t.entries.val.length ≤ v.index.entries.val.length + 1 := by
      cases fresh <;> simp_all
    have := h.size
    have := h.values
    simp only [put,bind_ok,uncurry_apply_pair,«structure».inputs.Vote.new,push]
    have wide : w.val.length ≤ m + 1 := by
      simp only [eq,List.length_append,List.length_singleton]
      omega
    refine returns rfl ⟨⟨good,?_,count.trans (by omega),wide,h.order.trans (Nat.le_succ m),
      h.original.trans (Nat.le_succ m),?_,?_,?_⟩,by simp [eq],rfl,rfl⟩
    · intro x hit
      simp only [eq,List.length_append,List.length_singleton]
      rcases more x hit with old | rfl
      · exact (h.keys x old).trans (Nat.lt_succ_self _)
      · simp
    · intro x hit
      simp only [eq,List.length_append,List.length_singleton]
      exact (h.listed x hit).trans (Nat.lt_succ_self _)
    all_goals
      intro x hit
      simp only [eq,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
    · exact h.marks x old
    · exact ⟨by simp,by simp⟩
    · exact h.first x old
    · simp

/- Each Grace weight is a word, while both accumulated votes are u64.
The old word-sized sum bound suffices on either target. -/
private theorem checked (x : U64) (y : Usize) (room : x.val + y.val ≤ Usize.max) :
    ∃ z, U64.checked_add x (UScalar.cast .U64 y) = some z ∧ z.val = x.val + y.val := by
  have cast : (UScalar.cast .U64 y).val = y.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 y
      (by cases System.Platform.numBits_eq <;> simp [*])
  have wide : Usize.max ≤ U64.max := by
    rcases Usize.bounds_eq with h|h
    · rw [h,U32.max_eq,U64.max_eq]
      decide
    exact h.le
  have fits : x.val + (UScalar.cast .U64 y).val ≤ U64.max := by
    rw [cast]
    exact room.trans wide
  obtain ⟨z,h,hv⟩ := RustBinder.total (U64.add_spec (x := x) (y := UScalar.cast .U64 y) fits)
  exact ⟨z,by simp only [U64.checked_add,core.num.checked_add_UScalar,h]; rfl,by rw [hv,cast]⟩

theorem marks_runs (q : Ground g s d) {n : graph.Node} (marks : Marked g s n a' b') :
    ∀ (v : «structure».inputs.Votes) (a b : Nat), Tally g v m a b →
      key.val < v.values.val.length → a + a' ≤ Usize.max → b + b' ≤ Usize.max →
        «structure».inputs.Votes.record_loop n v g s key ⦃ u => Tally g u m (a+a') (b+b') ⦄ := by
  induction marks with
  | @ends n a' b' stop =>
    intro v a b h low one two
    have done := h.weaken le_rfl (Nat.le_add_right a a') (Nat.le_add_right b b')
    rw [«structure».inputs.Votes.record_loop.eq_def]
    step with site_reads as ⟨o,read⟩
    cases o with
    | none => ends done
    | some r =>
      have known : s.sites.val[n.val]? = some (some r) := by
        cases site : s.sites.val[n.val]? <;> simp_all
      cases above : r.parent with
      | none =>
        simp only [above]
        ends done
      | some p =>
        simp only [above]
        step with expr_runs ((q.sites n).parent known above) as ⟨e,stored,_⟩
        have no := stop r p e known above stored
        cases term : e.term
        case Grace => exact (no _ _ _ term).elim
        all_goals ends done
  | @next n p r e x l r' a' b' known above stored mark _ ih =>
    intro v a b h low one two
    rw [«structure».inputs.Votes.record_loop.eq_def]
    step with site_reads as ⟨o,read⟩
    obtain rfl : o = some r := by rw [read,known]; rfl
    simp only [above]
    step with expr_runs ((q.sites n).parent known above) as ⟨e',stored',_⟩
    cases Option.some.inj (stored.symm.trans stored')
    simp only [mark]
    step with vote_edit low as ⟨w,back,old,write⟩
    have mem := List.mem_of_getElem? old
    obtain ⟨small,few⟩ := h.marks w mem
    obtain ⟨x1,add,sum⟩ := checked w.left l (by omega)
    obtain ⟨x2,plus,total⟩ := checked w.right r' (by omega)
    simp only [«structure».inputs.Vote.weight,add,plus,lift,bind_ok]
    have next := h.write (key := key) (x := {w with left := x1, right := x2})
      (Nat.le_add_right a l.val) (Nat.le_add_right b r'.val) (by dsimp only; omega)
      (by dsimp only; omega) (h.first w mem)
    have run := ih _ _ _ next (by simpa [RustM3.write_val] using low) (by omega) (by omega)
    rw [write]
    simpa only [Nat.add_assoc] using run

end RustM4.Configured.SourceScheduledSettlement
