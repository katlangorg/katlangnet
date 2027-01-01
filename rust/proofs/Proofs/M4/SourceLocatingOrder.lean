import Proofs.M4.SourceLocatingRounds

/-! The stage that orders the inputs. It reads each occurrence before it stores
it, and it takes the name of an input from a counted read once more. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open SourceScheduledSettlement (Reads)
open SourceScheduledReports (Stands)

variable {g : graph.Graph} {s u : scope.Scopes} {f t : «structure».Facts}

private theorem plain_low (g : graph.Graph) :
    ∀ n, Returns (fun m => m.val < g.nodes.val.length) («structure».plain_loop g n) := by
  apply «structure».plain_loop.fixpoint_induct g
    (motive := fun loop => ∀ n, Returns (fun m => m.val < g.nodes.val.length) (loop n))
  · frame_admissible
  intro loop ih n m run
  dsimp only at run
  obtain ⟨e,read,run⟩ := returned run
  have low := expr_stored read
  cases term : e.term <;> simp only [term] at run <;> first
    | (cases Result.ok_injective run; exact low)
    | exact ih _ _ run

private theorem leading_low {n : graph.Node} {b : Bool} {m : graph.Node}
    (run : «structure».order.Facts.leading f g s n b = .ok (some m)) :
    m.val < g.nodes.val.length := by
  unfold «structure».order.Facts.leading at run
  obtain ⟨e,_,run⟩ := returned run
  cases term : e.term <;> simp only [term] at run <;> try (cases Result.ok_injective run)
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,plain,run⟩ := returned run
    cases Result.ok_injective run
    exact plain_low g _ _ plain
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,plain,run⟩ := returned run
      cases Result.ok_injective run
      exact plain_low g _ _ plain
    cases Result.ok_injective run
  cases Result.ok_injective run

/-- All of these nodes are stored. -/
private def Filed (g : graph.Graph) (v : alloc.vec.Vec graph.Node) : Prop :=
  ∀ n ∈ v.val, n.val < g.nodes.val.length

private theorem Filed.push {v w : alloc.vec.Vec graph.Node} {n : graph.Node} (h : Filed g v)
    (low : n.val < g.nodes.val.length) (run : alloc.vec.Vec.push v n = .ok w) : Filed g w := by
  intro m hit
  rw [Access.Root.appended run] at hit
  rcases List.mem_append.mp hit with hit | hit
  · exact h m hit
  · cases List.mem_singleton.mp hit
    exact low

set_option maxHeartbeats 1600000 in
private theorem arranged_low (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes)
    (b : Bool) : ∀ it v, Filed g v →
      Returns (Filed g) («structure».order.Facts.arranged_loop it f g s b v) := by
  apply «structure».order.Facts.arranged_loop.fixpoint_induct f g s b
    (motive := fun loop => ∀ it v, Filed g v → Returns (Filed g) (loop it v))
  · frame_admissible
  intro loop ih it v h w run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨e,read,run⟩ := returned run
    have low := expr_stored read
    have both : (do
        let v1 ← alloc.vec.Vec.push v n
        let o1 ← «structure».order.Facts.leading f g s n b
        match o1 with
        | none => loop j v1
        | some callee => do
          let v2 ← alloc.vec.Vec.push v1 callee
          loop j v2) = .ok w → Filed g w := by
      intro run
      obtain ⟨_,push,run⟩ := returned run
      have one := h.push low push
      obtain ⟨o,lead,run⟩ := returned run
      cases o with
      | none => exact ih _ _ one _ run
      | some m =>
        obtain ⟨_,push,run⟩ := returned run
        exact ih _ _ (one.push (leading_low lead) push) _ run
    cases term : e.term <;> simp only [term] at run <;> first
      | exact both run
      | (obtain ⟨o,_,run⟩ := returned run
         cases o with
         | none => exact both run
         | some _ =>
           obtain ⟨_,_,run⟩ := returned run
           split at run
           · exact ih _ _ h _ run
           · exact both run)

private theorem arranged_filed {i : graph.Instance} {b : Bool} {v}
    (run : «structure».order.Facts.arranged f g s i b = .ok v) : Filed g v := by
  rw [«structure».order.Facts.arranged] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact arranged_low f g s b _ _ (fun n hit => by simp at hit) _ run

private theorem lowers (g : graph.Graph) (s : scope.Scopes) :
    ∀ it x, Lodged g x → Returns (Lodged g) («structure».order.Facts.order_loop it x g s) := by
  apply «structure».order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Lodged g x → Returns (Lodged g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih j x h _ run
    | some _ =>
      obtain ⟨⟨_,_⟩,write,run⟩ := returned run
      exact ih j _ (h.mark write _) _ run

private theorem reordered {i} (h : Lodged g f) (reads : Reads g)
    (run : «structure».inputs.Facts.reorder_inputs f g s i = .ok t) : Lodged g t := by
  unfold «structure».inputs.Facts.reorder_inputs at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨votes,count,run⟩ := returned run
  have held := named_tally reads count
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,keep,run⟩ := returned run
  have same : Lodged g y := by
    split at keep
    · obtain ⟨_,_,keep⟩ := returned keep
      cases Result.ok_injective keep
      exact h
    cases Result.ok_injective keep
    exact h
  obtain ⟨v,sort,run⟩ := returned run
  have held : Called g.names.words.val.length v := by
    split at sort
    · exact named_order held sort
    cases Result.ok_injective sort
    exact held
  obtain ⟨xs,choose,run⟩ := returned run
  obtain ⟨⟨y,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact same.write write {y with inputs := xs}
    ⟨(same.kept y (SourceScheduledRewriting.edited_at write).1).1,named_chosen held choose⟩

private theorem arranged {i} (h : Lodged g f) (reads : Reads g)
    (run : «structure».order.Facts.order f g s i = .ok t) : Lodged g t := by
  unfold «structure».order.Facts.order at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,loop,run⟩ := returned run
  have h := lowers g s _ _ h _ loop
  obtain ⟨v,list,run⟩ := returned run
  obtain ⟨⟨y,_⟩,write,run⟩ := returned run
  have h := h.write write {y with detected := v}
    ⟨arranged_filed list,(h.kept y (SourceScheduledRewriting.edited_at write).1).2⟩
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · exact reordered h reads run
  cases Result.ok_injective run
  exact h

private theorem marks_inner (g : graph.Graph) : ∀ it x, Lodged g x →
    Returns (Lodged g) («structure».order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply «structure».order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Lodged g x → Returns (Lodged g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih j {x with spreads := true} h.same _ run
    exact ih j x h _ run

private theorem marks_outer (g : graph.Graph) : ∀ it x, Lodged g x →
    Returns (Lodged g) («structure».order.Facts.order_inputs_loop0 it x g) := by
  apply «structure».order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Lodged g x → Returns (Lodged g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,inner,run⟩ := returned run
    exact ih j _ (marks_inner g _ _ h _ inner) _ run

private theorem sorted_bodies (g : graph.Graph) (reads : Reads g)
    (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Lodged g x → Returns (Lodged g) («structure».order.Facts.order_inputs_loop1 it x g
      v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply «structure».order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4
    i5 v5 v6 (motive := fun loop => ∀ it x, Lodged g x → Returns (Lodged g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,one,run⟩ := returned run
    exact ih j _ (arranged h reads one) _ run

private theorem republished (low : Lodged g f) : ∀ s i, Seated g s →
    Returns (fun p => p.1.val.length = g.bodies.val.length ∧
      ∀ b ∈ p.2.2.2.2.2.2.2.2.2.1.entries.val, b.capture.name.val < g.names.words.val.length)
      («structure».order.Facts.order_inputs_loop2 f g s i) := by
  apply «structure».order.Facts.order_inputs_loop2.fixpoint_induct f g
    (motive := fun loop => ∀ s i, Seated g s →
      Returns (fun p => p.1.val.length = g.bodies.val.length ∧
        ∀ b ∈ p.2.2.2.2.2.2.2.2.2.1.entries.val, b.capture.name.val < g.names.words.val.length)
        (loop s i))
  · frame_admissible
  intro loop ih s i h p run
  dsimp only at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨h.levels,h.names⟩
  | some id =>
    obtain ⟨_,publish,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact ih _ _ (h.publish low publish) _ run

/-- Ordered inputs keep every stored handle. -/
theorem ordered (h : Lodged g f) (reads : Reads g) (seat : Seated g s)
    (run : «structure».order.Facts.order_inputs f g s = .ok (t,u)) :
    Lodged g t ∧ Seated g u := by
  unfold «structure».order.Facts.order_inputs at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,two,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,three,run⟩ := returned run
  cases Result.ok_injective run
  have last := sorted_bodies g reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (marks_outer g _ _ h _ one) _
    two
  obtain ⟨levels,names⟩ := republished last s _ seat _ three
  exact ⟨last,levels,names⟩

private theorem verdicts (f : «structure».Facts) (g : graph.Graph) : ∀ s i, Seated g s →
    Returns (fun p => p.1.val.length = g.bodies.val.length ∧
      ∀ b ∈ p.2.2.2.2.2.2.2.2.2.1.entries.val, b.capture.name.val < g.names.words.val.length)
      («structure».deferred.Facts.opened_verdicts_loop f g s i) := by
  apply «structure».deferred.Facts.opened_verdicts_loop.fixpoint_induct f g
    (motive := fun loop => ∀ s i, Seated g s →
      Returns (fun p => p.1.val.length = g.bodies.val.length ∧
        ∀ b ∈ p.2.2.2.2.2.2.2.2.2.1.entries.val, b.capture.name.val < g.names.words.val.length)
        (loop s i))
  · frame_admissible
  intro loop ih s i h p run
  dsimp only at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨h.levels,h.names⟩
  | some id =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨v,mark,run⟩ := returned run
    have size : v.val.length = s.levels.val.length := by
      split at mark
      · obtain ⟨_,_,mark⟩ := returned mark
        split at mark
        · have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice scope.Level)
              s.levels.slice id = .ok (s.levels.val[id.val]?,s.levels.slice.set_opt id) :=
            RustM3.update _ _
          cases read : s.levels.val[id.val]? <;>
            simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at mark <;>
            cases Result.ok_injective mark
          · change (s.levels.slice.set_opt id none).val.length = _
            rw [Slice.set_opt_val_eq,unset]
            rfl
          · change (RustM3.write s.levels id _).val.length = _
            rw [RustM3.write_val,List.length_set]
        cases Result.ok_injective mark
        rfl
      cases Result.ok_injective mark
      rfl
    obtain ⟨_,_,run⟩ := returned run
    exact ih {s with levels := v} _ ⟨size.trans h.levels,h.names⟩ _ run

/-- The verdicts on opened names change no level count and no input. -/
theorem judged (seat : Seated g s)
    (run : «structure».deferred.Facts.opened_verdicts f g s = .ok u) : Seated g u := by
  unfold «structure».deferred.Facts.opened_verdicts at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨levels,names⟩ := verdicts f g s _ seat _ loop
  exact ⟨levels,names⟩

end RustM4.Configured.SourceLocating
