import Proofs.M4.SourceChoosingComposing

/-! The comparison of two stored lists. It walks both in step and ends,
because each turn finishes an item of the first list. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {M N : Nat} {p q : graph.Pattern}

/-- Waiting pairs of lists. Each pair weighs one more than the walk that is
left in its first list. -/
inductive Frames (g : graph.Graph) : Nat → List (graph.Patterns × graph.Patterns × Usize) → Prop
  | nil : Frames g 0 []
  | cons {x y : graph.Patterns} {i : Usize} {v : alloc.vec.Vec graph.Pattern} {xs : List graph.Pattern} {k : Nat}
      {rest : List (graph.Patterns × graph.Patterns × Usize)} (read : g.patterns.val[x.val]? = some v)
      (other : y.val < g.patterns.val.length) (walk : Patterns.Expansion g (v.val.drop i.val) xs)
      (more : Frames g k rest) : Frames g (xs.length + 1 + k) ((x,y,i)::rest)

private theorem Frames.long {k : Nat} {fs : List (graph.Patterns × graph.Patterns × Usize)}
    (h : Frames g k fs) : fs.length ≤ k := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ _ _ ih => simp only [List.length_cons]; omega

private theorem same_violation_runs (a b : Option signature.Violation) :
    signature.shapes.same_violation a b ⦃ _b => True ⦄ := by
  unfold signature.shapes.same_violation
  cases a with
  | none => cases b <;> exact returns rfl trivial
  | some x =>
    cases b with
    | none => exact returns rfl trivial
    | some y => cases x <;> cases y <;> exact returns rfl trivial

private theorem same_mode_runs (a b : graph.Mode) : signature.shapes.same_mode a b ⦃ _b => True ⦄ := by
  unfold signature.shapes.same_mode
  cases a <;> cases b <;> exact returns rfl trivial

/-- Two items agree at once, or the pair of their lists waits. -/
private theorem same_pattern_runs {z : walk.Pending (graph.Patterns × graph.Patterns × Usize)}
    {fs : List (graph.Patterns × graph.Patterns × Usize)} (h : Stack z fs) (room : fs.length < Usize.max) :
    signature.shapes.same_pattern p q z ⦃ _b r => Stack r fs ∨ ∃ x y, Patterns.child p = some x ∧
      Patterns.child q = some y ∧ Stack r ((x,y,0#usize)::fs) ⦄ := by
  have pair : ∀ x y : graph.Patterns, Patterns.child p = some x → Patterns.child q = some y →
      (do
        let r ← walk.Pending.push z (x,y,0#usize)
        ok (true,r)) ⦃ _b r => Stack r fs ∨ ∃ x y, Patterns.child p = some x ∧
          Patterns.child q = some y ∧ Stack r ((x,y,0#usize)::fs) ⦄ := by
    intro x y one two
    step with push_runs h _ room as ⟨r,more⟩
    exact .inr ⟨x,y,one,two,more⟩
  unfold signature.shapes.same_pattern
  cases one : p.kind <;> cases two : q.kind <;> dsimp only
  case Bind.Bind x y =>
    split
    · step with same_mode_runs as ⟨b⟩
      exact .inl h
    · exact returns rfl (.inl h)
  case Sequence.Sequence x y => exact pair x y (by simp [Patterns.child,one]) (by simp [Patterns.child,two])
  case List.List x y => exact pair x y (by simp [Patterns.child,one]) (by simp [Patterns.child,two])
  case Unpack.Unpack x y => exact pair x y (by simp [Patterns.child,one]) (by simp [Patterns.child,two])
  case Number.Number x y =>
    unfold graph.Number.same_representation
    step*
  all_goals exact returns rfl (.inl h)

private theorem same_loop_runs (shelf : Shelf g M N) : ∀ (z k : Nat)
    (r : walk.Pending (graph.Patterns × graph.Patterns × Usize))
    (fs : List (graph.Patterns × graph.Patterns × Usize)), 2 * k - fs.length = z → Stack r fs →
      Frames g k fs → k ≤ Usize.max → signature.shapes.same_loop r g ⦃ _b => True ⦄ := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
  intro k r fs size work frames room
  rw [signature.shapes.same_loop.eq_def]
  cases frames with
  | nil =>
    rw [work.nil,bind_ok]
    exact returns rfl trivial
  | @cons x y i v xs b rest read other walk more =>
    have short := more.long
    simp only [List.length_cons] at size
    obtain ⟨r1,pop,left⟩ := work.pop
    rw [pop,bind_ok]
    simp only [uncurry_apply_pair]
    have skip : signature.shapes.same_loop r1 g ⦃ _b => True ⦄ :=
      ih (2 * b - rest.length) (by omega) b r1 rest rfl left more (by omega)
    split
    · step with items_low (List.getElem?_eq_some_iff.mp read).1 as ⟨s,w,found,content⟩
      cases Option.some.inj (read.symm.trans found)
      step with items_low other as ⟨s1,w1,found1,content1⟩
      split
      · exact returns rfl trivial
      step with fetched as ⟨o,at'⟩
      rw [content] at at'
      cases o with
      | none => exact skip
      | some p =>
        dsimp only
        step with fetched as ⟨o1,at1⟩
        rw [content1] at at1
        cases o1 with
        | none => exact skip
        | some q =>
          have ahead : i.val < v.val.length := (List.getElem?_eq_some_iff.mp at'.symm).1
          have most := v.property
          have succ : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := RustM3.Layout.inc_val i (by omega)
          have here : v.val[i.val] = p := by
            rw [List.getElem?_eq_getElem ahead] at at'
            exact (Option.some.inj at').symm
          rw [List.drop_eq_getElem_cons ahead,here] at walk
          cases walk with
          | @node _ _ inner below after down deep across =>
            simp only [List.length_cons,List.length_append] at size room
            simp only [lift,bind_ok]
            step with push_runs left _ (by omega) as ⟨r2,one⟩
            have first : Frames g (after.length + 1 + b)
                ((x,y,core.num.Usize.saturating_add i 1#usize)::rest) :=
              .cons read other (by rw [succ]; exact across) more
            refine WP.spec_bind (same_pattern_runs (p := p) (q := q) one (by simp only [List.length_cons]; omega)) ?_
            rintro ⟨same,r3⟩ step'
            simp only [uncurry_apply_pair] at step' ⊢
            split
            · rcases step' with plain | ⟨cx,cy,downP,downQ,deeper⟩
              · exact ih _ (by simp only [List.length_cons]; omega) _ r3 _ rfl plain first (by omega)
              · rw [downP] at down
                obtain ⟨u,readC,rfl⟩ := down
                obtain ⟨ys,walkY,_⟩ := shelf.finite w1 (List.mem_of_getElem? found1)
                obtain ⟨u1,readD⟩ := child_stored walkY q (List.mem_of_getElem? at1.symm) downQ
                have second : Frames g (below.length + 1 + (after.length + 1 + b))
                    ((cx,cy,0#usize)::(x,y,core.num.Usize.saturating_add i 1#usize)::rest) :=
                  .cons readC (List.getElem?_eq_some_iff.mp readD).1 (by simpa using deep) first
                exact ih _ (by simp only [List.length_cons]; omega) _ r3 _ rfl deeper second (by omega)
            · exact returns rfl trivial
    · exact skip

/-- Two stored answers can be compared. -/
theorem comparing : Comparing := by
  intro g M N a b shelf room one two
  unfold signature.shapes.same
  step with same_violation_runs as ⟨f⟩
  split
  · obtain ⟨z,start,empty⟩ := Stack.fresh (graph.Patterns × graph.Patterns × Usize)
    have large := RustM3.spaceForSource
    rw [start,bind_ok]
    step with push_runs empty _ (by simp only [List.length_nil]; omega) as ⟨r,work⟩
    obtain ⟨v,read⟩ : ∃ v, g.patterns.val[a.patterns.val]? = some v := ⟨_,List.getElem?_eq_getElem one⟩
    obtain ⟨xs,walk,few⟩ := shelf.finite v (List.mem_of_getElem? read)
    exact same_loop_runs shelf _ (xs.length + 1 + 0) r _ rfl work (.cons read two (by simpa using walk) .nil) (by omega)
  · exact returns rfl trivial

end RustM4.Configured.SourceChoosing
