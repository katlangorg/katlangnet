import Proofs.M4.SourceRecordingCalls

/-! The rewrite of one occurrence. Its new form is good when the old one is. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root

variable {S : graph.Node → Prop} {N : Nat} {O : Nat → Prop} {g h : graph.Graph}
  {m u : overlay.Map} {n z w : graph.Node} {r : graph.Rows} {i : graph.Instance}
  {e f : rewrite.Rewrites} {b out : rewrite.Builder} {x y : budget.Meter} {sc : scope.Scopes}
  {s : signature.Selection} {d : signature.seal.Demand}

theorem good_fine {a : graph.Expression} (P : Sited S N O g m)
    (read : graph.Graph.expr g n = .ok a) (good : Good S N O g n) : Fine S N O g a.term := by
  obtain ⟨c,at_,fine⟩ := P.parts good
  cases Option.some.inj (at_.symm.trans (expr_read read))
  exact fine

/-- The receiver and the fallback of a good dot. -/
theorem fine_ends {p : graph.Node} {a c o} (fine : Fine S N O g (.Dot p a c o w)) :
    Good S N O g p ∧ Good S N O g w := by
  obtain ⟨_,es,at_,below⟩ := fine
  cases o with
  | none =>
    cases at_
    exact ⟨below _ (.head _),below _ (.tail _ (.head _))⟩
  | some r =>
    simp only [Ownership.children,Option.map_eq_some_iff] at at_
    obtain ⟨_,_,rfl⟩ := at_
    exact ⟨below _ (.head _),below _ (.tail _ (.head _))⟩

theorem made_invoke (P : Sited S N O g m)
    (call : rewrite.invoke g m n r = .ok (z,h,u)) :
    Step S N O g h u ∧ (Good S N O g n → Row S N O g r → Good S N O h z) := by
  unfold rewrite.invoke at call
  obtain ⟨a,read,call⟩ := returned call
  obtain ⟨t,pick,call⟩ := returned call
  obtain ⟨⟨z1,m1,g1⟩,make,call⟩ := returned call
  cases Result.ok_injective call
  have made := made_from P make
  refine ⟨made.toStep,fun good row => ?_⟩
  cases term : a.term with
  | Dot p c q o w =>
    simp only [term] at pick
    cases Result.ok_injective pick
    have ends := fine_ends (term ▸ good_fine P read good)
    exact made.good nofun (fine_dot ends.1 ends.2 fun q eq => by cases eq; exact row)
  | _ =>
    simp only [term] at pick
    cases Result.ok_injective pick
    exact made.good nofun (fine_call good row)

theorem made_insert (P : Sited S N O g m) (K : Kept S N O g e)
    (call : rewrite.Rewrites.insert_call e g m i d n r = .ok (z,f,h,u)) :
    Step S N O g h u ∧ Kept S N O h f ∧ (Good S N O g n → Row S N O g r → Good S N O h z) := by
  unfold rewrite.Rewrites.insert_call at call
  obtain ⟨⟨z1,g1,m1⟩,make,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨v,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨step,good⟩ := made_invoke P make
  exact ⟨step,(K.grow step.grows).same rfl rfl,good⟩

private theorem appended0 (xs : List graph.Node) : ∀ it ys o, Rest it xs →
    rewrite.Rewrites.lifted_receiver_loop0 it ys = .ok o → ∀ q ∈ o.val, q ∈ ys.val ∨ q ∈ xs := by
  induction xs with
  | nil =>
    intro it ys o rest call
    rw [rewrite.Rewrites.lifted_receiver_loop0,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact fun _ => .inl
  | cons a ws ih =>
    intro it ys o rest call q hit
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.Rewrites.lifted_receiver_loop0,step,bind_ok] at call
    obtain ⟨v,push,call⟩ := returned call
    rcases ih j v o rest call q hit with old | new
    · rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at old
      rcases old with old | rfl
      · exact .inl old
      · exact .inr (.head _)
    · exact .inr (.tail _ new)

private theorem appended1 (xs : List graph.Node) : ∀ it ys o, Rest it xs →
    rewrite.Rewrites.lifted_receiver_loop1 it ys = .ok o → ∀ q ∈ o.val, q ∈ ys.val ∨ q ∈ xs := by
  induction xs with
  | nil =>
    intro it ys o rest call
    rw [rewrite.Rewrites.lifted_receiver_loop1,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact fun _ => .inl
  | cons a ws ih =>
    intro it ys o rest call q hit
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.Rewrites.lifted_receiver_loop1,step,bind_ok] at call
    obtain ⟨v,push,call⟩ := returned call
    rcases ih j v o rest call q hit with old | new
    · rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at old
      rcases old with old | rfl
      · exact .inl old
      · exact .inr (.head _)
    · exact .inr (.tail _ new)

/-- A call of the fallback `w` with the expanded receiver `p` and the old arguments. -/
private theorem made_relaid {loop : Iter graph.Node → alloc.vec.Vec graph.Node →
      Result (alloc.vec.Vec graph.Node)}
    (appended : ∀ xs it ys o, Rest it xs → loop it ys = .ok o → ∀ q ∈ o.val, q ∈ ys.val ∨ q ∈ xs)
    {marker : graph.Member} {p : graph.Node} {a : Option graph.Rows} (P : Sited S N O g m)
    (call : (do
      let (n1,map1,arena1) ← overlay.Map.spread m g p marker
      let slots ← alloc.vec.Vec.push (alloc.vec.Vec.new graph.Node) n1
      match a with
      | none =>
        let (bundle,arena2) ← graph.Graph.bundle arena1 slots
        let (out1,map2,arena3) ← overlay.Map.from map1 arena2 n (.Call w bundle)
        ok (out1,arena3,map2)
      | some rows =>
        let s ← graph.Graph.bundle_items arena1 rows
        let iter ← SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s
        let slots1 ← loop iter slots
        let (bundle,arena2) ← graph.Graph.bundle arena1 slots1
        let (out1,map2,arena3) ← overlay.Map.from map1 arena2 n (.Call w bundle)
        ok (out1,arena3,map2)) = .ok (z,h,u)) :
    Step S N O g h u ∧ (Good S N O g p → Good S N O g w → (∀ r, a = some r → Row S N O g r) →
      Good S N O h z) := by
  obtain ⟨⟨n1,m1,g1⟩,spread,call⟩ := returned call
  dsimp only at call
  obtain ⟨slots,push,call⟩ := returned call
  have one := made_spread P spread
  have items := Host.pushedAny push
  have finish {v : alloc.vec.Vec graph.Node} (call : (do
      let (bundle,arena2) ← graph.Graph.bundle g1 v
      let (out1,map2,arena3) ← overlay.Map.from m1 arena2 n (.Call w bundle)
      ok (out1,arena3,map2)) = .ok (z,h,u)) :
      Step S N O g h u ∧ (Good S N O g w → (∀ q ∈ v.val, Good S N O g1 q) → Good S N O h z) := by
    obtain ⟨⟨r1,g2⟩,bundle,call⟩ := returned call
    dsimp only at call
    obtain ⟨⟨z1,m2,g3⟩,make,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨two,_,_,row⟩ := made_row one.placed bundle
    have three := made_from two.placed make
    exact ⟨(one.toStep.trans two).trans three.toStep,fun good all => three.good nofun
      (fine_call ((good.grow one.grows).grow two.grows) (row all))⟩
  have first (good : Good S N O g p) : ∀ q ∈ slots.val, Good S N O g1 q := by
    intro q hit
    rw [items] at hit
    simp only [new_val,List.nil_append,List.mem_singleton] at hit
    subst hit
    exact one.good nofun (fine_one rfl rfl good)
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
    refine ⟨step,fun p w row => good w fun q hit => ?_⟩
    obtain ⟨c,at_,vals⟩ := items_read read
    cases Result.ok_injective start
    rcases appended _ _ _ _ (rest_start s) walk q hit with old | new
    · exact first p q old
    · obtain ⟨_,c',at',fine⟩ := (row r rfl).grow one.grows
      cases Option.some.inj (at_.symm.trans at')
      exact fine q (vals ▸ new)

/-- A lifted receiver is good when the written one is. -/
theorem made_lifted (P : Sited S N O g m)
    (call : rewrite.Rewrites.lifted_receiver g m s n w = .ok (z,h,u)) :
    Step S N O g h u ∧ (Good S N O g w → Good S N O h z) := by
  have same (call : (.ok (w,g,m) : Result (graph.Node × graph.Graph × overlay.Map)) =
      .ok (z,h,u)) : Step S N O g h u ∧ (Good S N O g w → Good S N O h z) := by
    cases Result.ok_injective call
    exact ⟨.refl P,id⟩
  unfold rewrite.Rewrites.lifted_receiver at call
  obtain ⟨a,_,call⟩ := returned call
  cases term : a.term
  case Dot before _ _ _ _ =>
    simp only [term] at call
    obtain ⟨c,read,call⟩ := returned call
    cases own : c.term
    case Dot p a1 a2 o q =>
      simp only [own] at call
      have parts (good : Good S N O g w) : Good S N O g p ∧ Good S N O g q ∧
          ∀ r, o = some r → Row S N O g r := by
        have fine := own ▸ good_fine P read good
        refine ⟨(fine_ends fine).1,(fine_ends fine).2,fun r eq => ?_⟩
        subst eq
        exact Fine.row (.inr (.inr (.inr (.inr ⟨_,_,_,_,fine⟩))))
      obtain ⟨p1,_,call⟩ := returned call
      obtain ⟨b1,_,call⟩ := returned call
      split at call
      · obtain ⟨u1,_,call⟩ := returned call
        cases mark : u1.marker with
        | none =>
          simp only [mark] at call
          exact same call
        | some marker =>
          simp only [mark] at call
          obtain ⟨e2,_,call⟩ := returned call
          obtain ⟨b2,_,call⟩ := returned call
          obtain ⟨b3,_,call⟩ := returned call
          split at call
          · obtain ⟨e3,_,call⟩ := returned call
            obtain ⟨b4,_,call⟩ := returned call
            split at call
            · obtain ⟨step,good⟩ := made_relaid appended0 P call
              exact ⟨step,fun fine => good (parts fine).1 (parts fine).2.1 (parts fine).2.2⟩
            · exact same call
          · obtain ⟨b4,_,call⟩ := returned call
            split at call
            · obtain ⟨e3,_,call⟩ := returned call
              obtain ⟨b5,_,call⟩ := returned call
              split at call
              · obtain ⟨step,good⟩ := made_relaid appended1 P call
                exact ⟨step,fun fine => good (parts fine).1 (parts fine).2.1 (parts fine).2.2⟩
              · exact same call
            · exact same call
      · exact same call
    all_goals
      simp only [own] at call
      exact same call
  all_goals
    simp only [term] at call
    exact same call

end RustM4.Configured.SourceRecording
