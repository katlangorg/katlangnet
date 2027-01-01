import Proofs.M4.SourceRecordingBodies

/-! The detection makes the same kind of expressions as the rewrite. It gives
each recorded expression its first new form. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root

/-- A detection may choose any list. -/
abbrev Any (_ : graph.Patterns) : Prop := True

variable {S : graph.Node → Prop} {N : Nat} {O : Nat → Prop} {g g0 h : graph.Graph}
  {m u : overlay.Map} {n z w p : graph.Node} {r : graph.Rows} {i : graph.Instance}
  {sc : scope.Scopes} {fs : «structure».Facts}

private theorem lowered_loop (P : Sited S N O g m) (xs : List graph.Node) :
    ∀ it list out, Rest it xs → (∀ x ∈ xs, Good S N O g x) → (∀ x ∈ list.val, Good S N O g x) →
      overlay.Map.lowered_loop it m list = .ok out → ∀ x ∈ out.val, Good S N O g x := by
  induction xs with
  | nil =>
    intro it list out rest _ done call
    rw [overlay.Map.lowered_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact done
  | cons y ys ih =>
    intro it list out rest todo done call
    obtain ⟨next,step,rest⟩ := more rest
    rw [overlay.Map.lowered_loop,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨z,out_,call⟩ := returned call
    obtain ⟨list1,push,call⟩ := returned call
    refine ih next list1 out rest (fun x hit => todo x (.tail _ hit)) (fun x hit => ?_) call
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
    rcases hit with hit | rfl
    · exact done x hit
    · exact P.output out_ (todo y (.head _))

private theorem made_lowered {mm : graph.Member} {a : Option graph.Rows} (P : Sited S N O g m)
    (call : overlay.Map.lowered m g n mm p w a = .ok (z,u,h)) :
    Step S N O g h u ∧ (Good S N O g p → Good S N O g w → (∀ r, a = some r → Row S N O g r) →
      Good S N O h z) := by
  unfold overlay.Map.lowered at call
  obtain ⟨callee,out,call⟩ := returned call
  obtain ⟨n1,out1,call⟩ := returned call
  obtain ⟨⟨n2,m1,g1⟩,spread,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨slots,push,call⟩ := returned call
  have one := made_spread P spread
  have items := Host.pushedAny push
  have finish {v : alloc.vec.Vec graph.Node} (call : (do
      let (bundle,arena2) ← graph.Graph.bundle g1 v
      overlay.Map.from m1 arena2 n (.Call callee bundle)) = .ok (z,u,h)) :
      Step S N O g h u ∧ (Good S N O g w → (∀ q ∈ v.val, Good S N O g1 q) → Good S N O h z) := by
    obtain ⟨⟨r1,g2⟩,bundle,call⟩ := returned call
    dsimp only at call
    obtain ⟨two,_,_,row⟩ := made_row one.placed bundle
    have three := made_from two.placed call
    exact ⟨(one.toStep.trans two).trans three.toStep,fun good all => three.good nofun
      (fine_call (((P.output out good).grow one.grows).grow two.grows) (row all))⟩
  have first (good : Good S N O g p) : ∀ q ∈ slots.val, Good S N O g1 q := by
    intro q hit
    rw [items] at hit
    simp only [new_val,List.nil_append,List.mem_singleton] at hit
    subst hit
    exact one.good nofun (fine_one rfl rfl (P.output out1 good))
  cases a with
  | none =>
    obtain ⟨step,good⟩ := finish call
    exact ⟨step,fun p w _ => good w (first p)⟩
  | some r =>
    dsimp only at call
    obtain ⟨s,read,call⟩ := returned call
    obtain ⟨it,start,call⟩ := returned call
    obtain ⟨v,walk,call⟩ := returned call
    obtain ⟨step,good⟩ := finish call
    refine ⟨step,fun p w row => good w ?_⟩
    obtain ⟨c,at_,vals⟩ := items_read read
    cases Result.ok_injective start
    obtain ⟨_,c',at',fine⟩ := (row r rfl).grow one.grows
    cases Option.some.inj (at_.symm.trans at')
    exact lowered_loop one.placed _ _ _ _ (rest_start s) (vals ▸ fine) (first p) walk

private theorem made_edge (P : Sited S N O g m)
    (call : overlay.Map.detect_edge m g fs sc n = .ok (z,u,h)) :
    Step S N O g h u ∧ (Good S N O g n → Good S N O h z) := by
  unfold overlay.Map.detect_edge at call
  obtain ⟨a,read,call⟩ := returned call
  cases term : a.term
  case Dot receiver member site arguments fallback =>
    simp only [term] at call
    obtain ⟨selected,_,call⟩ := returned call
    cases low : selected.lowered with
    | some mm =>
      simp only [low] at call
      obtain ⟨step,good⟩ := made_lowered P call
      refine ⟨step,fun fine => ?_⟩
      have parts := term ▸ good_fine P read fine
      refine good (fine_ends parts).1 (fine_ends parts).2 fun r eq => ?_
      subst eq
      exact Fine.row (.inr (.inr (.inr (.inr ⟨_,_,_,_,parts⟩))))
    | none =>
      simp only [low] at call
      obtain ⟨⟨out,m1,g1⟩,children,call⟩ := returned call
      simp only [uncurry_apply_pair] at call
      obtain ⟨step,good⟩ := copied P children
      have stay (call : (.ok (out,m1,g1) : Result (graph.Node × overlay.Map × graph.Graph)) =
          .ok (z,u,h)) : Step S N O g h u ∧ (Good S N O g n → Good S N O h z) := by
        cases Result.ok_injective call
        exact ⟨step,good⟩
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => exact stay call
      | some edge =>
        dsimp only at call
        split at call
        · exact stay call
        obtain ⟨stamp,_,call⟩ := returned call
        obtain ⟨provider,_,call⟩ := returned call
        obtain ⟨b1,_,call⟩ := returned call
        obtain ⟨⟨stamp1,provenance⟩,_,call⟩ := returned call
        simp only [uncurry_apply_pair] at call
        obtain ⟨m2,stamped,call⟩ := returned call
        cases Result.ok_injective call
        exact ⟨⟨step.longer,step.bodies,step.placed.stamp stamped⟩,good⟩
  all_goals
    simp only [term] at call
    cases Result.ok_injective call
    exact ⟨.refl P,id⟩

private theorem made_detector (P : Sited S N O g m)
    (call : overlay.Map.detector m g fs sc n = .ok (z,u,h)) :
    Step S N O g h u ∧ (Good S N O g n → Good S N O h z) := by
  unfold overlay.Map.detector at call
  obtain ⟨a,read,call⟩ := returned call
  cases term : a.term
  case Dot =>
    simp only [term] at call
    exact made_edge P call
  case Read nm =>
    simp only [term] at call
    have parameter (call : overlay.Map.from m g n (.Parameter nm) = .ok (z,u,h)) :
        Step S N O g h u ∧ (Good S N O g n → Good S N O h z) := by
      have made := made_from P call
      exact ⟨made.toStep,fun _ => made.good nofun (fine_leaf rfl rfl)⟩
    obtain ⟨r1,_,call⟩ := returned call
    obtain ⟨b1,_,call⟩ := returned call
    split at call
    swap
    · exact copied P call
    obtain ⟨o,_,call⟩ := returned call
    obtain ⟨b2,_,call⟩ := returned call
    split at call
    · obtain ⟨b3,_,call⟩ := returned call
      split at call
      · exact parameter call
      · exact copied P call
    · exact parameter call
  all_goals
    simp only [term] at call
    exact copied P call

private theorem level_loop0 {v : alloc.vec.Vec graph.Node} (low : ∀ n ∈ v.val, n.val < N) :
    ∀ m g j, Pass S N Any g0 g m → Returns (fun q => Pass S N Any g0 q.2 q.1)
      (overlay.Map.level_loop0 m g fs sc v j) := by
  apply overlay.Map.level_loop0.fixpoint_induct fs sc v
    (motive := fun loop => ∀ m g j, Pass S N Any g0 g m →
      Returns (fun q => Pass S N Any g0 q.2 q.1) (loop m g j))
  · frame_admissible
  intro loop ih m g j T q call
  dsimp only at call
  split at call
  swap
  · cases Result.ok_injective call
    exact T
  obtain ⟨j1,_,call⟩ := returned call
  simp only [fetch,bind_ok,deref_val] at call
  split at call
  · exact ih _ _ _ T q call
  rename_i n here
  have small := low n (List.mem_of_getElem? here)
  obtain ⟨⟨new,m1,g1⟩,detect,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨step,good⟩ := made_detector T.placed detect
  have T1 := T.step step
  obtain ⟨o,_,call⟩ := returned call
  obtain ⟨⟨m2,new1⟩,naming,tail⟩ := returned call
  clear call
  simp only [uncurry_apply_pair] at tail
  have P2 : Sited S N Shut g1 m2 ∧ new1 = new := by
    cases o with
    | none =>
      cases Result.ok_injective naming
      exact ⟨step.placed,rfl⟩
    | some word =>
      dsimp only at naming
      obtain ⟨⟨_,i2⟩,_,naming⟩ := returned naming
      cases Result.ok_injective naming
      exact ⟨step.placed.same fun i p read => ⟨p,read,rfl⟩,rfl⟩
  obtain ⟨P2,rfl⟩ := P2
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,
    SourceScheduledRewriting.place_edit] at tail
  obtain ⟨v1,change,tail⟩ := returned tail
  obtain ⟨m3,replace,tail⟩ := returned tail
  have P3 : Sited S N Shut g1 {m2 with places := v1} := by
    cases read : m2.places.val[n.val]? with
    | none =>
      simp only [read] at change
      cases Result.ok_injective change
      simp only [RustM3.Slots.untouched]
      exact P2
    | some p =>
      simp only [read] at change
      cases Result.ok_injective change
      refine P2.same fun i q at_ => ?_
      change (RustM3.write m2.places n _).val[i]? = some q at at_
      rw [RustM3.write_val,List.getElem?_set] at at_
      split at at_
      · next same =>
        subst same
        split at at_
        · cases at_
          exact ⟨p,read,rfl⟩
        · cases at_
      · exact ⟨q,at_,rfl⟩
  have back : Good S N Shut g1 n → Good S N Shut g n := by
    intro fine
    cases fine with
    | old mem => exact .old mem
    | new late => exact absurd small (by omega)
  have P4 := P3.replace small (fun fine => good (back fine)) replace
  exact ih _ _ _ (T.step ⟨step.longer,step.bodies,P4⟩) q tail

private theorem level_loop1 {c : Usize} (xs : List scope.Row) : ∀ it g d q, Rest it xs →
    Pass S N Any g0 g m → overlay.Map.level_loop1 it m g c d = .ok q → Pass S N Any g0 q.1 m := by
  induction xs with
  | nil =>
    intro it g d q rest T call
    rw [overlay.Map.level_loop1,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact T
  | cons r rs ih =>
    intro it g d q rest T call
    obtain ⟨j,step,rest⟩ := more rest
    rw [overlay.Map.level_loop1,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨g1,publish,call⟩ := returned call
        exact ih _ _ _ _ rest (T.publish publish).1 call
      · exact ih _ _ _ _ rest T call
    · exact ih _ _ _ _ rest T call

/-- One more parameter list. -/
private theorem Pass.signature {v : alloc.vec.Vec graph.Pattern} {ps : graph.Patterns}
    (T : Pass S N Any g0 g m) (call : graph.Graph.signature g v = .ok (ps,h)) :
    Pass S N Any g0 h m := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨w,_,call⟩ := returned call
  cases Result.ok_injective call
  have G : Longer g {g with patterns := w} :=
    ⟨List.prefix_rfl,List.prefix_rfl,fun _ _ _ read => read,le_rfl⟩
  exact T.step ⟨G,rfl,T.placed.grow G.any⟩

private theorem Pass.level (T : Pass S N Any g0 g m)
    (low : ∀ l ∈ sc.levels.val, ∀ n ∈ l.occurrences.val, n.val < N)
    (call : overlay.Map.level m g fs sc i = .ok (u,h)) : Pass S N Any g0 h u := by
  unfold overlay.Map.level at call
  obtain ⟨l,level,call⟩ := returned call
  have mem : l ∈ sc.levels.val := by
    unfold scope.Scopes.level at level
    simp only [fetch,deref_val,bind_ok] at level
    split at level
    · simp at level
    · rename_i k here
      cases Result.ok_injective level
      exact List.mem_of_getElem? here
  obtain ⟨⟨m1,g1⟩,loop,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  have T1 := level_loop0 (low l mem) _ _ _ T _ loop
  simp only [core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨g2,i1⟩,loop1,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  have T2 := level_loop1 _ _ _ _ _ (rest_start _) T1 loop1
  obtain ⟨g3,publish,call⟩ := returned call
  obtain ⟨T3,_⟩ := T2.publish publish
  obtain ⟨s1,_,call⟩ := returned call
  obtain ⟨b1,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call
    exact T3
  obtain ⟨ps,_,call⟩ := returned call
  obtain ⟨⟨list,g4⟩,signature,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨a,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  have T4 := T3.signature signature
  refine T4.edit edit (fun c first fine => T4.opens _ c a first (edited edit).1 fine)
    (fun c first fine => ?_) (.inr trivial) (.inl rfl)
  obtain ⟨x,y,z⟩ := T4.sound _ c a first (edited edit).1 fine
  exact ⟨x,y,z⟩

private theorem detect_loop (low : ∀ l ∈ sc.levels.val, ∀ n ∈ l.occurrences.val, n.val < N)
    (xs : List graph.Instance) : ∀ it m g q, Rest it xs → Pass S N Any g0 g m →
      overlay.Map.detect_loop it m g fs sc.levels sc.order sc.earlier sc.start sc.regions sc.unused
        sc.sites sc.properties sc.captures sc.inferred sc.excluded sc.indexed sc.module_reads =
          .ok q → Pass S N Any g0 q.2 q.1 := by
  induction xs with
  | nil =>
    intro it m g q rest T call
    rw [overlay.Map.detect_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact T
  | cons r rs ih =>
    intro it m g q rest T call
    obtain ⟨j,step,rest⟩ := more rest
    rw [overlay.Map.detect_loop,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨m1,g1⟩,level,call⟩ := returned call
    exact ih _ _ _ _ rest (T.level low level) call

/-- The program of a detection. -/
theorem detected_pass (P : Sited S N Shut g m) (blank : Row S N Shut g 0#usize)
    (low : ∀ l ∈ sc.levels.val, ∀ n ∈ l.occurrences.val, n.val < N)
    (call : overlay.Map.detect m g fs sc = .ok (u,h)) : Pass S N Any g h u := by
  unfold overlay.Map.detect at call
  simp only [core.slice.Slice.iter,bind_ok] at call
  exact detect_loop low _ _ _ _ _ (rest_start _) (.start P blank) call

end RustM4.Configured.SourceRecording
