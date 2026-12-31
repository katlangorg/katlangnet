import Proofs.M4.SourceScheduledSettlementReads

/-! The two passes over the occurrences of one level. The first resolves
each name and may look once more behind the load directive, which costs
nothing before. The second goes backward and stores each receiver. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

theorem site_runs (s : scope.Scopes) (n : graph.Node) : scope.Scopes.site s n ⦃ _o => True ⦄ := by
  obtain ⟨x,run⟩ := SourceScheduledTables.site_halts s n
  exact returns run trivial

/-- The occurrences one level keeps. -/
def span (s : scope.Scopes) (i : graph.Instance) : Nat :=
  match s.levels.val[i.val]? with
  | some l => l.occurrences.val.length
  | none => 0

private theorem reads_loop (q : Ground g s d) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) : ∀ (xs : List graph.Node) (it : Iter graph.Node)
    (f : «structure».Facts) (c : «structure».solve.Changes), Rest it xs → (∀ n ∈ xs, Written g n) →
    Kept g past cap top (k + xs.length*(d+1)) f c →
    «structure».queries.Facts.reads_loop it f g s i c ⦃ u z => Kept g past cap top k u z ⦄ := by
  have up := q.climb i inside
  intro xs
  induction xs with
  | nil =>
    intro it f c pending _ kept
    rw [«structure».queries.Facts.reads_loop.eq_def,exhausted pending,bind_ok]
    ends (kept.weaken (by simp))
  | cons n ns ih =>
    intro it f c pending written kept
    obtain ⟨next,get,left⟩ := RustM2.more pending
    have at_ := written n List.mem_cons_self
    have rest : ∀ u z, Kept g past cap top (k + ns.length*(d+1)) u z →
        «structure».queries.Facts.reads_loop next u g s i z ⦃ u z => Kept g past cap top k u z ⦄ :=
      fun u z ok => ih next u z left (fun x hit => written x (List.mem_cons_of_mem _ hit)) ok
    have cost : k + (n :: ns).length*(d+1) = (k + ns.length*(d+1)) + d + 1 := by
      rw [List.length_cons]
      ring
    rw [cost] at kept
    generalize k + ns.length*(d+1) = j at kept rest
    have skip := rest f c (kept.weaken (by omega))
    obtain ⟨h,fuel⟩ := kept
    rw [«structure».queries.Facts.reads_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    step with expr_runs at_ as ⟨e,_,sound⟩
    cases t : e.term <;> rw [t] at sound <;> try exact skip
    all_goals
      have low : _ < g.names.words.val.length := sound
      dsimp only
      step with site_runs as ⟨o⟩
      cases o with
      | none => exact skip
      | some at_site =>
        refine via (fun _ => True) ?_ (fun chain _ => ?_)
        · split <;> ends trivial
        step with resolve_runs q h inside low chain fuel as ⟨r,z,ok,after,kept⟩
        refine via (fun x => x.1 = f ∧ x.2.1 = z ∧ Selected g x.2.2.1 ∧
          (x.2.2.2 = true → ∃ m, r = .Direct m)) ?_ ?_
        · cases r
          case Direct m =>
            refine via (fun _ => True) ?_ (fun b _ => ?_)
            · split <;> ends trivial
            ends ⟨rfl,rfl,ok,fun _ => ⟨m,rfl⟩⟩
          all_goals ends ⟨rfl,rfl,ok,by simp⟩
        · rintro ⟨u,y,r',b⟩ ⟨rfl,rfl,ok',direct⟩
          dsimp only at ok' direct ⊢
          refine via (fun x => Fuel g past cap top u x.1 j ∧ Selected g x.2) ?_ ?_
          · cases b with
            | false => ends ⟨after,ok'⟩
            | true =>
              obtain ⟨m,eq⟩ := direct rfl
              have same := kept m eq
              subst same
              simp only [↓reduceIte]
              refine via (fun _ => True) ?_ (fun b _ => ?_)
              · cases at_site.position <;> ends trivial
              split
              · ends ⟨after,ok'⟩
              step with opened_runs (k := j) q h low up _ false (fuel.weaken (by omega)) as
                ⟨r2,z2,lent,left2⟩
              refine via (fun x => Selected g x) ?_ (fun r3 ok3 => ?_)
              · cases r2 <;> first | ends trivial | ends ok' | ends lent.selected
              · ends ⟨left2,ok3⟩
          · rintro ⟨z3,r3⟩ ⟨left3,ok3⟩
            dsimp only at left3 ok3 ⊢
            step with at_runs h at_ as ⟨y3,back,_,ref,put⟩
            obtain ⟨held,same⟩ := put {y3 with resolution := r3} {ref with resolution := ok3}
            step with keep_runs held (left3.move same) as ⟨u4,z4,kept4⟩
            exact rest _ _ kept4

private theorem project_loop (q : Ground g s d) (v : alloc.vec.Vec graph.Node)
    (written : ∀ n ∈ v.val, Written g n) : ∀ r (i : Usize) (f : «structure».Facts)
    (c : «structure».solve.Changes), i.val = r → Kept g past cap top (k + r) f c →
    «structure».queries.Facts.project_loop f g s c v i ⦃ u z => Kept g past cap top k u z ⦄ := by
  intro r
  induction r with
  | zero =>
    intro i f c eq kept
    rw [«structure».queries.Facts.project_loop.eq_def]
    rw [ite_eq_right (show ¬ i > 0#usize by scalar_tac)]
    ends kept
  | succ r ih =>
    intro i f c eq kept
    rw [«structure».queries.Facts.project_loop.eq_def]
    rw [ite_eq_left (show i > 0#usize by scalar_tac)]
    have less : (core.num.Usize.saturating_sub i 1#usize).val = r := by
      rw [RustM3.sub_val]
      have : (1#usize : Usize).val = 1 := rfl
      omega
    simp only [lift,bind_ok,fetch,deref_val]
    cases read : v.val[(core.num.Usize.saturating_sub i 1#usize).val]? with
    | none => exact ih _ f c less (kept.weaken (by omega))
    | some n =>
      dsimp only
      step with expression_runs (k := k+r) q kept.1 (written n (List.mem_of_getElem? read))
        (kept.2.weaken (by omega)) as ⟨u,z,ok⟩
      exact ih _ u z less ok

/-- Resolve every name of one level. -/
theorem reads_runs (q : Ground g s d) {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    (h : Kept g past cap top (k + span s i*(d+1)) f c) :
    «structure».queries.Facts.reads f g s i c ⦃ u z => Kept g past cap top k u z ⦄ := by
  unfold «structure».queries.Facts.reads
  step with level_runs q inside as ⟨l,read,written⟩
  step with iter_runs l.occurrences as ⟨it,pending⟩
  exact reads_loop q inside _ it f c pending written (by simpa [span,read] using h)

/-- Both passes over one level. -/
theorem project_runs (q : Ground g s d) {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    (h : Kept g past cap top (k + span s i*(d+2)) f c) :
    «structure».queries.Facts.project f g s i c ⦃ u z => Kept g past cap top k u z ⦄ := by
  have cost : k + span s i*(d+2) = (k + span s i) + span s i*(d+1) := by ring
  rw [cost] at h
  unfold «structure».queries.Facts.project
  step with reads_runs q inside h as ⟨u,z,kept⟩
  step with level_runs q inside as ⟨l,read,written⟩
  exact project_loop q _ written l.occurrences.val.length _ u z rfl
    (by simpa [span,read] using kept)

end RustM4.Configured.SourceScheduledSettlement
