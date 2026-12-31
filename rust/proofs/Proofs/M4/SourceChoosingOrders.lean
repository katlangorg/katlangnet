import Proofs.M4.SourceChoosingTour

/-! The order of the units. The program comes first. A clause that loads a
module follows when the walk enters its body, and it comes once. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {t : overlay.Map} {R : graph.Node → Prop}
  {D : graph.Instance → Nat} {T : Nat}

/-- A clause that starts at a body is the one stored at its number. -/
theorem starts_runs {i : graph.Instance} (low : i.val < s.levels.val.length) :
    scope.deferred.Scopes.starts_region s i ⦃ o => ∀ r : Usize, o = some r →
      r.val ≠ 0 ∧ s.regions.val[r.val-1]? = some i ⦄ := by
  have read := List.getElem?_eq_getElem low
  unfold scope.deferred.Scopes.starts_region
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  split
  · rename_i nonzero
    simp only [lift,bind_ok,deref_val,fetch,lowered]
    split
    · exact returns rfl (by simp)
    · rename_i start found
      split
      · rename_i same
        refine returns rfl ?_
        rintro r eq
        cases eq
        exact ⟨fun h => (bne_iff_ne.mp nonzero) (UScalar.eq_of_val_eq h),same ▸ found⟩
      · exact returns rfl (by simp)
  · exact returns rfl (by simp)

/-- What the units chosen so far say about the bodies met so far. -/
structure Lined (s : scope.Scopes) (xs : List graph.Instance) (o : List Usize) : Prop where
  once : o.Nodup
  zero : 0#usize ∈ o
  named : ∀ r ∈ o, r = 0#usize ∨ r.val ≠ 0 ∧ ∃ i ∈ xs, s.regions.val[r.val-1]? = some i
  few : o.length ≤ 1 + xs.length

theorem Lined.more {xs : List graph.Instance} {o : List Usize} (h : Lined s xs o) {i : graph.Instance}
    (new : i ∉ xs) {r : Usize} (at_r : r.val ≠ 0 ∧ s.regions.val[r.val-1]? = some i) :
    Lined s (xs ++ [i]) (o ++ [r]) := by
  refine ⟨?_,by simp [h.zero],?_,by simp only [List.length_append,List.length_cons,List.length_nil]; have := h.few; omega⟩
  · rw [List.nodup_append]
    refine ⟨h.once,by simp,?_⟩
    intro a ha b hb eq
    cases List.mem_singleton.mp hb
    subst eq
    rcases h.named a ha with rfl | ⟨_,j,mem,read⟩
    · exact at_r.1 rfl
    · rw [at_r.2] at read
      cases read
      exact new mem
  · intro a mem
    rcases List.mem_append.mp mem with old | last
    · rcases h.named a old with zero | ⟨ne,j,mem,read⟩
      · exact .inl zero
      · exact .inr ⟨ne,j,by simp [mem],read⟩
    · cases List.mem_singleton.mp last
      exact .inr ⟨at_r.1,i,by simp,at_r.2⟩

theorem Lined.wider {xs : List graph.Instance} {o : List Usize} (h : Lined s xs o) (i : graph.Instance) :
    Lined s (xs ++ [i]) o := by
  refine ⟨h.once,h.zero,?_,by simp only [List.length_append]; have := h.few; omega⟩
  intro a mem
  rcases h.named a mem with zero | ⟨ne,j,mem,read⟩
  · exact .inl zero
  · exact .inr ⟨ne,j,by simp [mem],read⟩

theorem order_loop_runs (f : Furnished g s t R D T) (levels : s.levels.val.length = g.bodies.val.length)
    (big : T + 1 < Usize.max) : ∀ (q : Nat) (k : completion.Completion) (xs : List graph.Instance)
      (o : alloc.vec.Vec Usize), Tour g s t R D T k xs q → q < Usize.max → Lined s xs o.val →
      signature.select.Selection.order_loop t g s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads o k
        ⦃ z => ∃ xs, Lined s xs z.val ⦄ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k xs o tour room line
    rw [signature.select.Selection.order_loop.eq_def]
    step with next_runs (s := s) f (by omega) tour room as ⟨e,z,goes⟩
    rcases goes with rfl | ⟨told,ys,r,tour',less,kind⟩
    · exact returns rfl ⟨xs,line⟩
    have again : ∀ o' : alloc.vec.Vec Usize, Lined s ys o'.val →
        signature.select.Selection.order_loop t g s.levels s.order s.earlier s.start s.regions s.unused s.sites
          s.properties s.captures s.inferred s.excluded s.indexed s.module_reads o' z
          ⦃ z => ∃ xs, Lined s xs z.val ⦄ := fun o' line' => ih r less z ys o' tour' (by omega) line'
    cases e with
    | none => exact returns rfl ⟨xs,line⟩
    | some e =>
      cases e with
      | Enter x =>
        rcases kind with ⟨_,bad⟩ | ⟨x',eq,new,rfl⟩
        · exact absurd rfl (bad x)
        cases eq
        have low : x.body.val < g.bodies.val.length := told _ rfl
        dsimp only
        step with starts_runs (s := s) (levels ▸ low : x.body.val < s.levels.val.length) as ⟨n,found⟩
        cases n with
        | none => exact again o (line.wider _)
        | some n =>
          have few := few_bodies f _ tour'.low
          have total := f.total _ tour'.met.nodup tour'.low
          have := line.few
          simp only [List.length_append,List.length_cons,List.length_nil] at few
          step with alloc.vec.Vec.push_spec o n (by omega) as ⟨o',size⟩
          exact again o' (by rw [size]; exact line.more new (found n rfl))
      | _ =>
        have same : ys = xs := by
          rcases kind with ⟨same,_⟩ | ⟨x,bad,_⟩
          · exact same
          · cases bad
        subst same
        exact again o line

/-- The units in their order. The program is one of them, and none repeats. -/
theorem order_runs (f : Furnished g s t R D T) (levels : s.levels.val.length = g.bodies.val.length)
    (big : T + 1 < Usize.max) (first : ∀ i, s.order.val[0]? = some i → i.val < g.bodies.val.length)
    (c : signature.Selection) :
    signature.select.Selection.order c g s t ⦃ o => o.val.Nodup ∧ ∀ r ∈ o.val, r.val ≤ s.regions.val.length ⦄ := by
  have space := RustM3.spaceForSource
  have done : ∀ o : alloc.vec.Vec Usize, (∃ xs, Lined s xs o.val) →
      o.val.Nodup ∧ ∀ r ∈ o.val, r.val ≤ s.regions.val.length := by
    rintro o ⟨xs,line⟩
    refine ⟨line.once,fun r mem => ?_⟩
    rcases line.named r mem with rfl | ⟨ne,i,_,read⟩
    · simp
    · have := (List.getElem?_eq_some_iff.mp read).1
      omega
  unfold signature.select.Selection.order
  step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new Usize) 0#usize (by simp [alloc.vec.Vec.new]; omega) as ⟨o,single⟩
  have line : Lined s [] o.val := by
    have : o.val = [0#usize] := by simpa [alloc.vec.Vec.new] using single
    rw [this]
    exact ⟨by simp,by simp,by simp,by simp⟩
  refine via (fun _ => True) (by unfold alloc.vec.Vec.is_empty; exact returns rfl trivial) ?_
  intro b _
  split
  · exact returns rfl (done o ⟨[],line⟩)
  · step with tour_starts (s := s) (g := g) (t := t) (R := R) (D := D) (T := T) first as ⟨k,tour⟩
    exact WP.spec_mono (order_loop_runs f levels big (1+T) k [] o tour (by omega) line) done

end RustM4.Configured.SourceChoosing
