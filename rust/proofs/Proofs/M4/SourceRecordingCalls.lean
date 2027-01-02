import Proofs.M4.SourceRecordingBuilder

/-! The calls that a rewrite makes. Their row lists come from a builder or
from an earlier call with the same arguments. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root

variable {S : graph.Node → Prop} {N : Nat} {O O' : Nat → Prop} {g g0 h : graph.Graph}
  {m u : overlay.Map} {n z : graph.Node} {r c p o first tail : graph.Rows}
  {e f : rewrite.Rewrites} {b out : rewrite.Builder} {x y : budget.Meter}

/-- The row lists that a rewrite keeps for later calls are good. -/
structure Kept (S : graph.Node → Prop) (N : Nat) (O : Nat → Prop) (g : graph.Graph)
    (e : rewrite.Rewrites) : Prop where
  bundles : ∀ r ∈ e.bundles.val, Row S N O g r
  arranged : ∀ r ∈ e.arranged.values.val, Row S N O g r

theorem Kept.move (K : Kept S N O g e) (G : Widened O g h)
    (more : ∀ r, O' r → O r ∨ g.rows.val.length ≤ r) : Kept S N O' h e :=
  ⟨fun r hit => (K.bundles r hit).move G more,fun r hit => (K.arranged r hit).move G more⟩

theorem Kept.grow (K : Kept S N O g e) (G : Widened O g h) : Kept S N O h e :=
  K.move G fun _ o => .inl o

theorem Kept.same (K : Kept S N O g e) (one : f.bundles = e.bundles)
    (two : f.arranged = e.arranged) : Kept S N O g f :=
  ⟨one ▸ K.bundles,two ▸ K.arranged⟩

private theorem cached_row {k : catalog.Key} (K : Kept S N O g e)
    (call : rewrite.Rewrites.cached e k = .ok (some r)) : Row S N O g r := by
  unfold rewrite.Rewrites.cached at call
  obtain ⟨i,_,call⟩ := returned call
  cases i with
  | none => cases Result.ok_injective call
  | some i =>
    simp only [fetch,deref_val,bind_ok] at call
    split at call
    · cases Result.ok_injective call
    · exact K.bundles r (List.mem_of_getElem? (Result.ok_injective call))

private theorem registered {k : catalog.Key} (K : Kept S N O g e) (row : Row S N O g r)
    (call : rewrite.Rewrites.register e k r = .ok f) : Kept S N O g f := by
  unfold rewrite.Rewrites.register at call
  obtain ⟨⟨_,c⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨fun q hit => ?_,K.arranged⟩
  change q ∈ v.val at hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with hit | rfl
  · exact K.bundles q hit
  · exact row

private theorem put_grows (call : rewrite.put g r n = .ok h) (here : O r.val) : Widened O g h := by
  obtain ⟨nodes,links,_,size,others,_⟩ := put_rows call
  exact ⟨nodes ▸ List.prefix_rfl,links ▸ List.prefix_rfl,
    fun i v shut read => (others i fun eq => shut (eq ▸ here)).trans read,size.ge⟩

private theorem both_nil : Both O r [] = fun i => O i ∨ i = r.val := by
  funext i
  simp [Both,Opened]

private theorem Laid.put (L : Laid S N O g0 r g m) (good : Good S N (fun i => O i ∨ i = r.val) g n)
    (call : rewrite.put g r n = .ok h) : Laid S N O g0 r h m := by
  have F : Fill S N O g0 r [] g m := by
    refine ⟨L.grows,L.bodies,both_nil ▸ L.placed,trivial,?_,?_⟩
    · rintro i (rfl | ⟨_,_,_,bad,_⟩)
      · exact L.late
      · cases bad
    · rintro i (rfl | ⟨_,_,_,bad,_⟩)
      · rw [both_nil]
        exact L.items
      · cases bad
  have next := F.put (.inl rfl) (both_nil ▸ good) call
  refine ⟨next.grows,next.bodies,next.late _ (.inl rfl),both_nil ▸ next.placed,?_⟩
  have := next.items _ (.inl rfl)
  rw [both_nil] at this
  exact this

private theorem composed_loop : ∀ g j, Laid S N O g0 first g m →
    Row S N (fun i => O i ∨ i = first.val) g tail →
      Returns (fun h => Laid S N O g0 first h m) (rewrite.Rewrites.composed_loop g first tail j) := by
  apply rewrite.Rewrites.composed_loop.fixpoint_induct first tail
    (motive := fun loop => ∀ g j, Laid S N O g0 first g m →
      Row S N (fun i => O i ∨ i = first.val) g tail →
        Returns (fun h => Laid S N O g0 first h m) (loop g j))
  · frame_admissible
  intro loop ih g j L row h call
  dsimp only at call
  obtain ⟨s,read,call⟩ := returned call
  obtain ⟨v,at_,items⟩ := items_read read
  simp only [fetch,bind_ok] at call
  cases here : s.val[j.val]? with
  | none =>
    simp only [here] at call
    cases Result.ok_injective call
    exact L
  | some n =>
    simp only [here] at call
    obtain ⟨g1,put,call⟩ := returned call
    obtain ⟨j1,_,call⟩ := returned call
    have good : Good S N (fun i => O i ∨ i = first.val) g n := by
      obtain ⟨_,w,same,fine⟩ := row
      cases Option.some.inj (at_.symm.trans same)
      exact fine n (items ▸ List.mem_of_getElem? here)
    exact ih g1 j1 (L.put good put) (row.grow (put_grows put (.inr rfl))) h call

private theorem made_suffix {ps : graph.Patterns} {t : signature.lists.Form} (P : Sited S N O g m)
    (work : Stack b.work []) (K : Kept S N O g e)
    (call : rewrite.Rewrites.suffix e g m b ps t = .ok (r,f,h,u,out)) :
    Step S N O g h u ∧ Kept S N O h f ∧ Row S N O h r := by
  unfold rewrite.Rewrites.suffix at call
  dsimp only at call
  obtain ⟨k,_,call⟩ := returned call
  obtain ⟨o,cache,call⟩ := returned call
  cases o with
  | some q =>
    cases Result.ok_injective call
    exact ⟨.refl P,K,cached_row K cache⟩
  | none =>
    dsimp only at call
    obtain ⟨s,_,call⟩ := returned call
    obtain ⟨⟨q,b1,g1,m1⟩,part,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨e1,keep,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨step,row⟩ := (made_part P work part).2.closed P
    exact ⟨step,registered (K.grow step.grows) row keep,row⟩

private theorem made_composed {ps : graph.Patterns} {t : signature.lists.Form}
    (P : Sited S N O g m) (work : Stack b.work []) (K : Kept S N O g e)
    (call : rewrite.Rewrites.composed e g m b ps t = .ok (r,f,h,u,out)) :
    Step S N O g h u ∧ Kept S N O h f ∧ Row S N O h r := by
  unfold rewrite.Rewrites.composed at call
  obtain ⟨⟨first,b1,g1,m1⟩,part,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨tail,e1,g2,m2,b2⟩,suffix,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨g3,loop,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨work,L⟩ := made_part P work part
  have more : ∀ i, (O i ∨ i = r.val) → O i ∨ g.rows.val.length ≤ i := by
    rintro i (out | rfl)
    · exact .inl out
    · exact .inr L.late
  obtain ⟨step,keep,row⟩ := made_suffix L.placed work (K.move L.grows.any more) suffix
  have L2 : Laid S N O g r g2 u := by
    refine ⟨L.grows.trans step.longer,step.bodies.trans L.bodies,L.late,step.placed,?_⟩
    obtain ⟨v,read,items⟩ := L.items
    exact ⟨v,step.longer.rows _ v id read,fun x hit => (items x hit).grow step.grows⟩
  have L3 := composed_loop g2 0#usize L2 row _ loop
  obtain ⟨done,own⟩ := L3.closed P
  refine ⟨done,?_,own⟩
  have G : Widened (fun i => O i ∨ i = r.val) g2 h := by
    suffices all : ∀ g j, Returns (fun h => Widened (fun i => O i ∨ i = r.val) g h)
        (rewrite.Rewrites.composed_loop g r tail j) from all g2 0#usize h loop
    apply rewrite.Rewrites.composed_loop.fixpoint_induct r tail
      (motive := fun loop => ∀ g j, Returns (fun h => Widened (fun i => O i ∨ i = r.val) g h)
        (loop g j))
    · frame_admissible
    intro loop ih g j h call
    dsimp only at call
    obtain ⟨s,_,call⟩ := returned call
    obtain ⟨n,_,call⟩ := returned call
    cases n with
    | none =>
      cases Result.ok_injective call
      exact .refl _
    | some n =>
      dsimp only at call
      obtain ⟨g1,put,call⟩ := returned call
      obtain ⟨j1,_,call⟩ := returned call
      exact (put_grows put (.inr rfl)).trans (ih g1 j1 h call)
  exact (keep.move G fun _ => .inl).move (.refl _) fun _ o => .inl (.inl o)

private theorem made_share {s : signature.Selection} {i : graph.Instance} {d : signature.seal.Demand}
    (P : Sited S N O g m) (work : Stack b.work []) (K : Kept S N O g e)
    (call : rewrite.Rewrites.share e g m b s i d = .ok (r,f,h,u)) :
    Step S N O g h u ∧ Kept S N O h f ∧ Row S N O h r := by
  unfold rewrite.Rewrites.share at call
  dsimp only at call
  obtain ⟨k0,_,call⟩ := returned call
  obtain ⟨o,_,call⟩ := returned call
  obtain ⟨k1,_,call⟩ := returned call
  obtain ⟨b1,_,call⟩ := returned call
  obtain ⟨k2,_,call⟩ := returned call
  obtain ⟨it,_,call⟩ := returned call
  obtain ⟨k3,_,call⟩ := returned call
  obtain ⟨o1,cache,call⟩ := returned call
  cases o1 with
  | some q =>
    cases Result.ok_injective call
    exact ⟨.refl P,K,cached_row K cache⟩
  | none =>
    dsimp only at call
    obtain ⟨b2,_,call⟩ := returned call
    obtain ⟨⟨e1,g1,m1,args⟩,make,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨e2,keep,call⟩ := returned call
    cases Result.ok_injective call
    have built (make : (do
        let (args1,_,arena2,map2) ← rewrite.Builder.build b g m d.patterns
        .ok (e,arena2,map2,args1)) = .ok (e1,h,u,r)) :
        Step S N O g h u ∧ Kept S N O h e1 ∧ Row S N O h r := by
      obtain ⟨⟨a,b3,g2,m2⟩,build,make⟩ := returned make
      cases Result.ok_injective make
      obtain ⟨step,row⟩ := made_build P work build
      exact ⟨step,K.grow step.grows,row⟩
    have all : Step S N O g h u ∧ Kept S N O h e1 ∧ Row S N O h r := by
      split at make
      · obtain ⟨o2,_,make⟩ := returned make
        cases o2 with
        | none => exact built make
        | some part =>
          dsimp only at make
          obtain ⟨⟨a,e3,g2,m2,b3⟩,compose,make⟩ := returned make
          cases Result.ok_injective make
          exact made_composed P work K compose
      · exact built make
    exact ⟨all.1,registered all.2.1 all.2.2 keep,all.2.2⟩

/-- Supplies can change the sources, the ordinary names and the key, keeping the work stack. -/
theorem supplied_work {a : graph.Capture} {s : rewrite.Source} {i : Usize}
    (call : rewrite.forward.Builder.supply b a s i = .ok out) : out.work = b.work := by
  unfold rewrite.forward.Builder.supply at call
  dsimp only at call
  obtain ⟨⟨_,i1⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨b1,_,call⟩ := returned call
  split at call
  · obtain ⟨b2,_,call⟩ := returned call
    split at call
    · cases Result.ok_injective call
      rfl
    · obtain ⟨⟨fresh,names⟩,_,call⟩ := returned call
      simp only [uncurry_apply_pair] at call
      split at call
      · obtain ⟨v,_,call⟩ := returned call
        cases Result.ok_injective call
        rfl
      · cases Result.ok_injective call
        rfl
  · cases Result.ok_injective call
    rfl

theorem new_work {own : Bool} (call : rewrite.Builder.new own = .ok b) :
    Stack b.work [] := by
  unfold rewrite.Builder.new at call
  obtain ⟨k,_,call⟩ := returned call
  obtain ⟨i,_,call⟩ := returned call
  obtain ⟨names,_,call⟩ := returned call
  obtain ⟨w,new,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨s,run,stack⟩ := Stack.fresh rewrite.Step
  cases Result.ok_injective (run.symm.trans new)
  exact stack

private theorem sources_work {sc : scope.Scopes} {i : graph.Instance} : ∀ x b c,
    Stack b.work [] → Returns (fun q => ∀ b, q.1 = some b → Stack b.work [])
      (rewrite.forward.Rewrites.sources_loop g e sc i x b c) := by
  apply rewrite.forward.Rewrites.sources_loop.fixpoint_induct g e sc i
    (motive := fun loop => ∀ x (b : rewrite.Builder) c, Stack b.work [] →
      Returns (fun q => ∀ b, q.1 = some b → Stack b.work []) (loop x b c))
  · frame_admissible
  intro loop ih x b c work q call
  dsimp only at call
  obtain ⟨⟨o,c1⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  cases o with
  | none =>
    dsimp only at call
    split at call
    · cases Result.ok_injective call
      exact nofun
    · cases Result.ok_injective call
      rintro _ ⟨⟩
      exact work
  | some p =>
    dsimp only at call
    obtain ⟨⟨b1,x1⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · cases kind : p.kind with
      | Bind a =>
        simp only [kind] at call
        obtain ⟨o1,_,call⟩ := returned call
        cases o1 with
        | none =>
          cases Result.ok_injective call
          exact nofun
        | some s =>
          dsimp only at call
          obtain ⟨b2,supply,call⟩ := returned call
          exact ih _ _ _ (supplied_work supply ▸ work) q call
      | _ =>
        simp only [kind] at call
        exact ih _ _ _ work q call
    · exact ih _ _ _ work q call

theorem made_demanded {sc : scope.Scopes} {s : signature.Selection}
    {a : graph.Instance × graph.Node} {o : Option (signature.seal.Demand × graph.Rows)}
    (P : Sited S N O g m) (K : Kept S N O g e)
    (call : rewrite.Rewrites.demanded e g m sc s a x = .ok (o,f,h,u,y)) :
    Step S N O g h u ∧ Kept S N O h f ∧ ∀ d r, o = some (d,r) → Row S N O h r := by
  obtain ⟨i,n⟩ := a
  unfold rewrite.Rewrites.demanded at call
  dsimp only at call
  obtain ⟨usage,_,call⟩ := returned call
  cases demand : usage.demand with
  | none =>
    simp only [demand] at call
    cases Result.ok_injective call
    exact ⟨.refl P,K,nofun⟩
  | some d =>
    simp only [demand] at call
    split at call
    · cases Result.ok_injective call
      exact ⟨.refl P,K,nofun⟩
    obtain ⟨k,_,call⟩ := returned call
    obtain ⟨b1,_,call⟩ := returned call
    obtain ⟨k1,_,call⟩ := returned call
    obtain ⟨⟨b2,x1⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨o1,get,call⟩ := returned call
      cases o1 with
      | some q =>
        cases Result.ok_injective call
        refine ⟨.refl P,K,fun d r eq => ?_⟩
        cases eq
        unfold catalog.Table.get at get
        obtain ⟨j,_,get⟩ := returned get
        cases j with
        | none => cases Result.ok_injective get
        | some j =>
          simp only [fetch,deref_val] at get
          exact K.arranged _ (List.mem_of_getElem? (Result.ok_injective get))
      | none =>
        dsimp only at call
        obtain ⟨⟨o2,x2⟩,sources,call⟩ := returned call
        simp only [uncurry_apply_pair] at call
        cases o2 with
        | none =>
          cases Result.ok_injective call
          exact ⟨.refl P,K,nofun⟩
        | some b3 =>
          dsimp only at call
          obtain ⟨⟨r1,e1,g1,m1⟩,share,call⟩ := returned call
          simp only [uncurry_apply_pair] at call
          obtain ⟨t,insert,call⟩ := returned call
          cases Result.ok_injective call
          have work : Stack b3.work [] := by
            unfold rewrite.forward.Rewrites.sources at sources
            obtain ⟨b4,new,sources⟩ := returned sources
            obtain ⟨c,_,sources⟩ := returned sources
            exact sources_work _ _ _ (new_work new) _ sources _ rfl
          obtain ⟨step,keep,row⟩ := made_share P work K share
          refine ⟨step,⟨keep.bundles,fun q hit => ?_⟩,fun d r eq => by cases eq; exact row⟩
          change q ∈ t.values.val at hit
          unfold catalog.Table.insert at insert
          obtain ⟨⟨⟨_,fresh⟩,c⟩,_,insert⟩ := returned insert
          simp only [uncurry_apply_pair] at insert
          split at insert
          · obtain ⟨v,push,insert⟩ := returned insert
            cases Result.ok_injective insert
            change q ∈ v.val at hit
            rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
            rcases hit with hit | rfl
            · exact keep.arranged q hit
            · exact row
          · cases Result.ok_injective insert
            exact keep.arranged q hit
    · cases Result.ok_injective call
      exact ⟨.refl P,K,nofun⟩

end RustM4.Configured.SourceRecording
