import Proofs.M4.SourceClauseArrivalSelection

/-! The two publications of a row have its original width. An alias can
clear the output of its own body, and only at an entered address. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel RustM2 Ownership SourceRecording
open Access.Root

variable {a g h : graph.Graph} {O : graph.Instance → Prop} {m : overlay.Map}
  {i : graph.Instance} {r q : graph.Rows} {k : Nat}

def Priced (g : graph.Graph) (r : graph.Rows) (k : Nat) :=
  ∃ v, g.rows.val[r.val]? = some v ∧ v.val.length ≤ k

structure Prices (O : graph.Instance → Prop) (a g : graph.Graph) : Prop where
  body : ∀ (i : graph.Instance) x, a.bodies.val[i.val]? = some x →
    ∃ y, g.bodies.val[i.val]? = some y ∧ (¬O i → y.kind = x.kind ∧ y.parameters = x.parameters) ∧
      Priced g y.opens (rowWidth a x.opens) ∧ Priced g y.output (rowWidth a x.output)

theorem Priced.width (p : Priced g r k) : rowWidth g r ≤ k := by
  obtain ⟨v,get,le⟩ := p
  simpa only [rowWidth,get,Option.map_some,Option.getD_some] using le

theorem Priced.keep (p : Priced g r k) (stay : ∀ (j : Nat) v, g.rows.val[j]? = some v →
    h.rows.val[j]? = some v) : Priced h r k := by
  obtain ⟨v,get,le⟩ := p
  exact ⟨v,stay _ _ get,le⟩

theorem Prices.start (edges : Edges g) : Prices O g g := by
  have one (r : graph.Rows) (low : r.val < g.rows.val.length) : Priced g r (rowWidth g r) :=
    ⟨_,List.getElem?_eq_getElem low,by simp [rowWidth,List.getElem?_eq_getElem low]⟩
  refine ⟨fun i x get => ⟨x,get,fun _ => ⟨rfl,rfl⟩,?_,?_⟩⟩
  · exact one _ (edges.entries x (List.mem_of_getElem? get)).1
  exact one _ (edges.entries x (List.mem_of_getElem? get)).2.1

theorem Prices.keep (p : Prices O a g) (bs : h.bodies = g.bodies)
    (stay : ∀ (j : Nat) v, g.rows.val[j]? = some v → h.rows.val[j]? = some v) : Prices O a h := by
  constructor
  intro i x get
  obtain ⟨y,hit,same,left,right⟩ := p.body _ _ get
  exact ⟨y,by rw [bs]; exact hit,same,left.keep stay,right.keep stay⟩

theorem Prices.weaken {P : graph.Instance → Prop} (p : Prices O a g)
    (sub : ∀ i, O i → P i) : Prices P a g := by
  constructor
  intro i x get
  obtain ⟨y,hit,same,left,right⟩ := p.body _ _ get
  exact ⟨y,hit,fun no => same (fun live => no (sub _ live)),left,right⟩

theorem Prices.step {S N u} (p : Prices O a g)
    (step : Step S N Shut g h u) : Prices O a h :=
  p.keep step.bodies (fun _ _ => step.longer.rows _ _ not_false)

theorem Prices.parameters {x back ps} (p : Prices O a g) (live : O i)
    (edit : graph.Graph.edit g i = .ok (x,back)) :
    Prices O a (back {x with parameters := ps}) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  constructor
  intro j b get
  obtain ⟨y,hit,same,left,right⟩ := p.body _ _ get
  by_cases eq : j = i
  · subst j
    cases Option.some.inj (read.symm.trans hit)
    exact ⟨_,Lowering.put_self read _,fun no => absurd live no,left,right⟩
  exact ⟨_,(Lowering.put_other _ eq _).trans hit,same,left,right⟩

private theorem bundle_loop (xs : List graph.Node) : ∀ it c list d out, Rest it xs →
    overlay.Map.bundle_loop it m c list = .ok (d,out) →
      out.val.length = list.val.length + xs.length := by
  induction xs with
  | nil =>
    intro it c list d out rest call
    rw [overlay.Map.bundle_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    rfl
  | cons y ys ih =>
    intro it c list d out rest call
    obtain ⟨next,step,rest⟩ := more rest
    rw [overlay.Map.bundle_loop,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,push,call⟩ := returned call
    rw [ih _ _ _ _ _ rest call,Host.pushedAny push,List.length_append,
      List.length_singleton,List.length_cons]
    omega

private theorem Priced.bundle (p : Priced g r k)
    (call : overlay.Map.bundle m g r = .ok (q,h)) : Priced h q k := by
  unfold overlay.Map.bundle at call
  obtain ⟨s,read,call⟩ := returned call
  obtain ⟨v,at_,items⟩ := items_read read
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok] at call
  obtain ⟨⟨c,list⟩,walk,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨u,stored,low⟩ := p
    cases Option.some.inj (at_.symm.trans stored)
    have len := bundle_loop _ _ _ _ _ _ (rest_start _) walk
    unfold graph.Graph.bundle at call
    obtain ⟨rs,push,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨list,?_,?_⟩
    · change rs.val[g.rows.val.length]? = _
      rw [Host.pushedAny push,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    simpa [len,items] using low
  cases Result.ok_injective call
  exact p

theorem Prices.publish {S N} (p : Prices O a g) (placed : Sited S N Shut g m)
    (call : overlay.Map.publish m g i = .ok h) : Prices O a h := by
  unfold overlay.Map.publish at call
  obtain ⟨x,read,call⟩ := returned call
  have read := (Admit.body_iff ..).mp read
  obtain ⟨⟨targets,g1⟩,one,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨rows,g2⟩,two,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨x1,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  have first := (copied_row placed one).1
  have second := (copied_row first.placed two).1
  obtain ⟨read',rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  have same := read'
  rw [second.bodies,first.bodies,read] at same
  cases Option.some.inj same
  constructor
  intro j b get
  by_cases eq : j = i
  · subst j
    obtain ⟨y,hit,kind,left,right⟩ := p.body i b get
    cases Option.some.inj (read.symm.trans hit)
    have one' := (left.bundle one).keep (h := g2) (fun _ _ => second.longer.rows _ _ not_false)
    have two' := (right.keep (h := g1) (fun _ _ => first.longer.rows _ _ not_false)).bundle two
    exact ⟨_,Lowering.put_self read' _,kind,one',two'⟩
  obtain ⟨y,hit,kind,left,right⟩ := ((p.step first).step second).body j b get
  exact ⟨_,(Lowering.put_other _ eq _).trans hit,kind,left,right⟩

theorem Prices.alias {s f} (p : Prices O a g) (live : O i)
    (zero : Priced g 0#usize 0) (call : rewrite.alias g m f s i = .ok h) : Prices O a h := by
  have stored : ∃ x, g.bodies.val[i.val]? = some x := by
    rw [rewrite.alias] at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨x,lookup,_⟩ := returned call
    exact ⟨x,(Admit.body_iff ..).mp lookup⟩
  obtain ⟨x,get⟩ := stored
  rcases Transport.publish get call with rfl | ⟨_,_,_,_,change⟩
  · exact p
  have rows : h.rows = g.rows := (congrArg (·.rows) change.arena :)
  have keep : ∀ (j : Nat) v, g.rows.val[j]? = some v → h.rows.val[j]? = some v := by rw [rows]; simp
  constructor
  intro j b at_
  obtain ⟨y,hit,same,left,right⟩ := p.body j b at_
  by_cases eq : j = i
  · subst j
    cases Option.some.inj (get.symm.trans hit)
    obtain ⟨u,row,le⟩ := zero
    exact ⟨_,change.here,fun no => absurd live no,left.keep keep,u,keep _ _ row,by omega⟩
  exact ⟨_,(change.others j eq).trans hit,same,left.keep keep,right.keep keep⟩

end RustM4.Configured.SourceClauseArrival
