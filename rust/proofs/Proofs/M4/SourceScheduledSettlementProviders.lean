import Proofs.M4.SourceScheduledSettlementReads
import Proofs.M4.SourceScheduledSettlementSteps

/-! Resolve the open targets of one body. A target stops waiting after its
first pending part, so each records at most one wait and one provider. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

private theorem namespace_runs (h : Held g f) {o : «structure».Open} (ok : Provided g o)
    (fuel : Free g past cap top k f c (o = .Pending)) :
    «structure».opens.Facts.open_namespace f o c ⦃ r z => Provided g r ∧
      Free g past cap top k f z (r = .Pending) ⦄ := by
  unfold «structure».opens.Facts.open_namespace
  cases o
  case Provider b =>
    dsimp only
    step with summary_runs h ok as ⟨x,_,good⟩
    step with free_runs (fuel.2 (by simp)) ok good.direct as ⟨v,z,low,left⟩
    cases v
    case Pending => ends ⟨trivial,left.1,by simp⟩
    case Known i => ends ⟨low,.full (left.2 (by simp))⟩
    all_goals ends ⟨trivial,.full (left.2 (by simp))⟩
  case Pending => ends ⟨trivial,fuel.1,by simp⟩
  all_goals ends ⟨trivial,.full (fuel.2 (by simp))⟩

private theorem step_runs (q : Ground g s d) (h : Held g f) {n : graph.Node} (at_ : Written g n)
    {o : «structure».Open} (ok : Provided g o) :
    «structure».opens.Facts.open_step f g s n o ⦃ r => Provided g r ∧
      (o = .Pending → r = .Pending) ⦄ := by
  unfold «structure».opens.Facts.open_step
  cases o <;> try ends ⟨trivial,by simp⟩
  dsimp only
  step with expr_runs at_ as ⟨e⟩
  cases e.term <;> try ends ⟨trivial,by simp⟩
  dsimp only
  step with exported_runs q h as ⟨m,low⟩
  cases m with
  | none =>
    dsimp only
    step with member_runs q as ⟨p⟩
    cases p <;> ends ⟨trivial,by simp⟩
  | some m =>
    dsimp only
    step with property_runs q (low m rfl) as ⟨p,inside⟩
    ends ⟨inside,by simp⟩

private theorem first_runs (q : Ground g s d) (h : Held g f) {n : graph.Node} (at_ : Written g n) :
    «structure».opens.Facts.open_head f g n ⦃ r => Provided g r ⦄ := by
  unfold «structure».opens.Facts.open_head
  step with expr_runs at_ as ⟨e,_,sound⟩
  cases t : e.term <;> rw [t] at sound <;> try ends trivial
  case Block i => ends sound
  case Read k =>
    dsimp only
    step with reference_runs h at_ as ⟨r,_,good⟩
    have found := good.resolution
    cases eq : r.resolution <;> rw [eq] at found <;> try ends trivial
    dsimp only
    step with property_runs q found as ⟨p,inside⟩
    ends inside

private theorem target_loop (q : Ground g s d) : ∀ m (x : walk.Pending graph.Node)
    (f : «structure».Facts) (c : «structure».solve.Changes) (o : «structure».Open),
    x.cursor.val = m → Stack (Written g) 1024 x → Held g f → Provided g o →
    Free g past cap top k f c (o = .Pending) →
    «structure».opens.Facts.target_loop x f g s c o ⦃ r u z => Provided g r ∧
      Kept g past cap top k u z ⦄ := by
  intro m
  induction m with
  | zero =>
    intro x f c o eq stack h ok fuel
    rw [«structure».opens.Facts.target_loop.eq_def]
    step with pop_runs stack as ⟨r,y,_,low⟩
    cases r with
    | none => ends ⟨ok,h,fuel.1⟩
    | some n =>
      have := (low n rfl).2
      omega
  | succ m ih =>
    intro x f c o eq stack h ok fuel
    rw [«structure».opens.Facts.target_loop.eq_def]
    step with pop_runs stack as ⟨r,y,rest,low⟩
    cases r with
    | none => ends ⟨ok,h,fuel.1⟩
    | some n =>
      obtain ⟨at_,less⟩ := low n rfl
      dsimp only
      step with step_runs q h at_ ok as ⟨p,ok1,still⟩
      have free : Free g past cap top k f c (p = .Pending) :=
        ⟨fuel.1,fun new => fuel.2 (fun old => new (still old))⟩
      step with namespace_runs h ok1 free as ⟨p2,z,ok2,left⟩
      step with at_runs h at_ as ⟨a,back,_,good,put⟩
      obtain ⟨one,same⟩ := put {a with «open» := p2} {good with provider := ok2}
      exact ih y _ z p2 (by omega) rest one ok2
        ⟨left.1.move same,fun new => (left.2 new).move same⟩

/-- One open target, from its head to its last step. -/
theorem target_runs (q : Ground g s d) (h : Kept g past cap top (k+1) f c) {n : graph.Node}
    (at_ : Written g n) :
    «structure».opens.Facts.target f g s n c ⦃ r u z => Provided g r ∧ Kept g past cap top k u z ⦄ := by
  unfold «structure».opens.Facts.target
  step with route_runs at_ as ⟨a,x,low,stack⟩
  step with first_runs q h.1 low as ⟨o,ok⟩
  step with namespace_runs h.1 ok (.full h.2) as ⟨p,z,ok2,left⟩
  step with at_runs h.1 low as ⟨r,back,_,good,put⟩
  obtain ⟨one,same⟩ := put {r with «open» := p} {good with provider := ok2}
  exact target_loop q _ x _ z p rfl stack one ok2
    ⟨left.1.move same,fun new => (left.2 new).move same⟩

/-- The open targets one body writes. -/
def targets (g : graph.Graph) (i : graph.Instance) : Nat :=
  match g.bodies.val[i.val]? with
  | some a =>
    match g.rows.val[a.opens.val]? with
    | some v => v.val.length
    | none => 0
  | none => 0

private theorem Fuel.widen {j : Nat} (h : Fuel g past cap top f c k) (le : top ≤ j) : Fuel g past cap j f c k :=
  ⟨h.waits,h.low,h.saved,h.carried,h.found,h.offered.trans le,h.account,h.grown⟩

private theorem providers_loop (q : Ground g s d) (i : graph.Instance) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (f : «structure».Facts)
    (c : «structure».solve.Changes) (list : alloc.vec.Vec «structure».Provider)
    (seen : scope.Index Unit) (closed : Bool) (m : Nat), Rest it xs → (∀ n ∈ xs, Written g n) →
    Kept g past cap m (k + xs.length) f c → m + xs.length ≤ top → top ≤ Usize.max →
    (∀ p ∈ list.val, p.key.val < g.bodies.val.length) →
    list.val.length + xs.length ≤ Usize.max → Aligned seen →
    seen.entries.val.length + xs.length ≤ Usize.max →
    ∃ u z v b, «structure».opens.Facts.providers_loop it f g s i c list seen closed =
      .ok (u,i,z,v,b) ∧ Kept g past cap top k u z ∧ ∀ p ∈ v.val, p.key.val < g.bodies.val.length := by
  intro xs
  induction xs with
  | nil =>
    intro it f c list seen closed m pending _ kept wide _ keys _ _ _
    refine ⟨f,c,list,closed,?_,⟨kept.1,(kept.2.weaken (by simp)).widen (by simpa using wide)⟩,keys⟩
    rw [«structure».opens.Facts.providers_loop.eq_def,exhausted pending,bind_ok]
    rfl
  | cons n ns ih =>
    intro it f c list seen closed m pending written kept wide small keys room aligned space
    obtain ⟨next,get,left⟩ := RustM2.more pending
    simp only [List.length_cons] at kept wide room space
    obtain ⟨⟨o,u,z⟩,run,ok,held⟩ := finishes (target_runs (k := k + ns.length) q
      (h := ⟨kept.1,kept.2.weaken (by omega)⟩) (written n List.mem_cons_self))
    have rest : ∀ b, ∃ u' z' v b', «structure».opens.Facts.providers_loop next u g s i z list seen b =
        .ok (u',i,z',v,b') ∧ Kept g past cap top k u' z' ∧ ∀ p ∈ v.val, p.key.val < g.bodies.val.length :=
      fun b => ih next u z list seen b m left (fun x hit => written x (List.mem_cons_of_mem _ hit))
        held (by omega) small keys (by omega) aligned (by omega)
    rw [«structure».opens.Facts.providers_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair,run,bind_ok]
    cases o
    case Provider key =>
      dsimp only
      obtain ⟨fresh,w,add,good,_,change⟩ := Ownership.insert aligned key 0#usize () (by omega)
      simp only [add,bind_ok,uncurry_apply_pair]
      have grown : w.entries.val.length ≤ seen.entries.val.length + 1 := by
        cases fresh <;> simp_all
      cases fresh with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte]
        exact ih next u z list w closed m left (fun x hit => written x (List.mem_cons_of_mem _ hit))
          held (by omega) small keys (by omega) good (by omega)
      | true =>
        have size := held.2.offered
        obtain ⟨v,push,eq⟩ := RustM2.push list (⟨n,key⟩ : «structure».Provider) (by omega)
        obtain ⟨new,t,put,good',_,change'⟩ := Ownership.insert held.1.provided i key () (by omega)
        have wider : t.entries.val.length ≤ m + 1 := by
          cases new <;> simp_all
          omega
        simp only [↓reduceIte,push,bind_ok,put,uncurry_apply_pair]
        refine ih next _ z v w closed (m+1) left
          (fun x hit => written x (List.mem_cons_of_mem _ hit))
          ⟨{held.1 with provided := good'},held.2.waits,held.2.low,held.2.saved,held.2.carried,
            held.2.found,wider,held.2.account,held.2.grown⟩
          (by omega) small ?_ (by simp only [eq,List.length_append,List.length_singleton]; omega)
          good (by omega)
        intro p hit
        simp only [eq,List.mem_append,List.mem_singleton] at hit
        rcases hit with old | rfl
        · exact keys p old
        · exact ok
    all_goals exact rest _

/-- All open targets of one body, with the provider list they give. -/
theorem providers_runs (q : Ground g s d) {i : graph.Instance} (inside : i.val < g.bodies.val.length)
    (listed : i ∈ s.order.val) {m : Nat} (h : Kept g past cap m (k + targets g i) f c)
    (wide : m + targets g i ≤ top) (small : top ≤ Usize.max) :
    «structure».opens.Facts.providers f g s i c ⦃ u z => Kept g past cap top k u z ⦄ := by
  have done : Kept g past cap top k f c := ⟨h.1,(h.2.weaken (Nat.le_add_right ..)).widen (by omega)⟩
  unfold «structure».opens.Facts.providers
  step with summary_runs h.1 inside as ⟨x⟩
  split
  · ends done
  obtain ⟨seen,make,aligned,none_,_⟩ := Ownership.empty Unit
  rw [make,bind_ok]
  step with body_runs q inside as ⟨a,read,_⟩
  obtain ⟨v,row,written⟩ := q.opens i listed a read
  have items : graph.Graph.bundle_items g a.opens = .ok (alloc.vec.Vec.deref v) := by
    simp [graph.Graph.bundle_items,fetch,deref_val,row]
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
      (alloc.vec.Vec.deref v) = .ok ⟨alloc.vec.Vec.deref v,0⟩ := rfl
  have pending : Rest ⟨alloc.vec.Vec.deref v,0⟩ v.val := by
    simpa only [deref_val] using rest_start (alloc.vec.Vec.deref v)
  have size : targets g i = v.val.length := by simp [targets,read,row]
  rw [size] at h wide
  obtain ⟨u,z,list,closed,run,kept,keys⟩ := providers_loop q i v.val _ f c
    (alloc.vec.Vec.new _) seen true m pending written h wide small (by simp)
    (by have := v.property; simp) aligned (by have := v.property; simp [none_])
  simp only [items,start,run,bind_ok,uncurry_apply_pair]
  refine via (fun y => Kept g past cap top k u y) ?_ (fun y ok => ?_)
  · split
    · ends ⟨kept.1,kept.2.keep rfl ⟨rfl,rfl⟩⟩
    · step with summary_runs kept.1 inside as ⟨x'⟩
      split
      · ends ⟨kept.1,kept.2.keep rfl ⟨rfl,rfl⟩⟩
      · ends kept
  · step with edit_runs ok.1 inside as ⟨y',back,_,good,put⟩
    obtain ⟨one,same⟩ := put {y' with providers := list, closed} {good with providers := keys}
    ends ⟨one,ok.2.move same⟩

end RustM4.Configured.SourceScheduledSettlement
