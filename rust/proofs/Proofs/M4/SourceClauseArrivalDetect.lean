import Proofs.M4.SourceClauseArrivalWidths

/-! Follow detection with the slot-by-slot row bounds. The detector
can also publish holders that are outside the ordinary entry order. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceRecording
open Access.Root

variable {S : graph.Node → Prop} {N : Nat} {g g0 h a : graph.Graph}
  {m u : overlay.Map} {i : graph.Instance} {O : graph.Instance → Prop}
  {sc : scope.Scopes} {fs : «structure».Facts}

private theorem level_loop0 {v : alloc.vec.Vec graph.Node} (low : ∀ n ∈ v.val, n.val < N) :
    ∀ m g j, Pass S N SourceRecording.Any g0 g m → Prices O a g →
      Returns (fun q => Pass S N SourceRecording.Any g0 q.2 q.1 ∧ Prices O a q.2)
      (overlay.Map.level_loop0 m g fs sc v j) := by
  apply overlay.Map.level_loop0.fixpoint_induct fs sc v
    (motive := fun loop => ∀ m g j, Pass S N SourceRecording.Any g0 g m →
      Prices O a g → Returns (fun q => Pass S N SourceRecording.Any g0 q.2 q.1 ∧ Prices O a q.2) (loop m g j))
  · frame_admissible
  intro loop ih m g j T paid q call
  dsimp only at call
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨T,paid⟩
  obtain ⟨j1,_,call⟩ := returned call
  simp only [fetch,bind_ok,deref_val] at call
  split at call
  · exact ih _ _ _ T paid q call
  rename_i n here
  have small := low n (List.mem_of_getElem? here)
  obtain ⟨⟨new,m1,g1⟩,detect,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨step,good⟩ := (prior% SourceRecordingDetect Configured.SourceRecording.made_detector) T.placed detect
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
  exact ih _ _ _ (T.step ⟨step.longer,step.bodies,P4⟩) (paid.step step) q tail

private theorem level_loop1 {c : Usize} (xs : List scope.Row) : ∀ it g d q, Rest it xs →
    Pass S N SourceRecording.Any g0 g m → Prices O a g → overlay.Map.level_loop1 it m g c d = .ok q →
      Pass S N SourceRecording.Any g0 q.1 m ∧ Prices O a q.1 ∧ q.2 = c := by
  induction xs with
  | nil =>
    intro it g d q rest T paid call
    rw [overlay.Map.level_loop1,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨T,paid,rfl⟩
  | cons r rs ih =>
    intro it g d q rest T paid call
    obtain ⟨j,step,rest⟩ := more rest
    rw [overlay.Map.level_loop1,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨g1,publish,call⟩ := returned call
        exact ih _ _ _ _ rest (T.publish publish).1 (paid.publish T.placed publish) call
      · exact ih _ _ _ _ rest T paid call
    · exact ih _ _ _ _ rest T paid call

private theorem level (T : Pass S N SourceRecording.Any g0 g m)
    (low : ∀ l ∈ sc.levels.val, ∀ n ∈ l.occurrences.val, n.val < N)
    (live : O i) (paid : Prices O a g) (call : overlay.Map.level m g fs sc i = .ok (u,h)) :
    Pass S N SourceRecording.Any g0 h u ∧ Prices O a h := by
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
  obtain ⟨T1,first⟩ := level_loop0 (low l mem) _ _ _ T paid _ loop
  simp only [core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨g2,i1⟩,loop1,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨T2,second,owner⟩ := level_loop1 _ _ _ _ _ (rest_start _) T1 first loop1
  change i1 = i at owner
  subst i1
  obtain ⟨g3,publish,call⟩ := returned call
  obtain ⟨T3,_⟩ := T2.publish publish
  have third := second.publish T2.placed publish
  obtain ⟨s1,_,call⟩ := returned call
  obtain ⟨b1,_,call⟩ := returned call
  split at call
  · cases Result.ok_injective call
    exact ⟨T3,third⟩
  obtain ⟨ps,_,call⟩ := returned call
  obtain ⟨⟨list,g4⟩,signature,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨a,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  have T4 := (prior% SourceRecordingDetect Configured.SourceRecording.Pass.signature) T3 signature
  refine ⟨?_,?_⟩
  · refine T4.edit edit (fun c first fine => T4.opens _ c a first (edited edit).1 fine)
      (fun c first fine => ?_) (.inr trivial) (.inl rfl)
    obtain ⟨x,y,z⟩ := T4.sound _ c a first (edited edit).1 fine
    exact ⟨x,y,z⟩
  unfold graph.Graph.signature at signature
  obtain ⟨_,_,signature⟩ := returned signature
  obtain ⟨_,_,signature⟩ := returned signature
  cases Result.ok_injective signature
  refine Prices.parameters ?_ live edit
  exact third.keep rfl (fun _ _ h => h)

private theorem detect_loop (low : ∀ l ∈ sc.levels.val, ∀ n ∈ l.occurrences.val, n.val < N)
    (xs : List graph.Instance) : ∀ it m g q, Rest it xs → (∀ i ∈ xs, O i) →
      Pass S N SourceRecording.Any g0 g m → Prices O a g → overlay.Map.detect_loop it m g fs sc.levels sc.order sc.earlier sc.start sc.regions sc.unused
        sc.sites sc.properties sc.captures sc.inferred sc.excluded sc.indexed sc.module_reads =
          .ok q → Prices O a q.2 := by
  induction xs with
  | nil =>
    intro it m g q rest _ T paid call
    rw [overlay.Map.detect_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact paid
  | cons r rs ih =>
    intro it m g q rest inside T paid call
    obtain ⟨j,step,rest⟩ := more rest
    rw [overlay.Map.detect_loop,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨m1,g1⟩,work,call⟩ := returned call
    obtain ⟨next,now⟩ := level T low (inside r List.mem_cons_self) paid work
    exact ih _ _ _ _ rest (fun _ h => inside _ (.tail _ h)) next now call

theorem detection (P : Sited S N Shut g m) (blank : Row S N Shut g 0#usize)
    (low : ∀ l ∈ sc.levels.val, ∀ n ∈ l.occurrences.val, n.val < N)
    (inside : ∀ i ∈ sc.order.val, O i)
    (initial : Prices O a g) (call : overlay.Map.detect m g fs sc = .ok (u,h)) :
    Prices O a h := by
  unfold overlay.Map.detect at call
  simp only [core.slice.Slice.iter,bind_ok] at call
  refine detect_loop low _ _ _ _ _ (rest_start _) ?_ (.start P blank) initial call
  rwa [deref_val]

end RustM4.Configured.SourceClauseArrival
