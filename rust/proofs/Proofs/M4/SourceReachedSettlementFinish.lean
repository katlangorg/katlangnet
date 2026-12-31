import Proofs.M4.SourceReachedSettlementLoop

/-! The end of the solver. Every body without a final answer gets the names it
could not decide and the inputs it chose, the last projection pays for each
ordered body, and bodies of open regions recover their opened rows. A summary
keeps no more names than its level has reads, so the two tables of noted names
have room for all of them. -/

namespace RustM4.Configured.SourceReachedSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement Agreed
open katlang_kernel.«structure».solve

variable {g : graph.Graph} {b s : scope.Scopes} {d n k : Nat} {f : «structure».Facts}
  {m : budget.Meter} {i : graph.Instance}

/-- The number of recorded expressions of some bodies. -/
def total (z : scope.Scopes) (xs : List graph.Instance) : Nat := (xs.map (span z)).sum

/-- The number of places counts the expressions of all ordered bodies. -/
theorem counted_total (q : Ground g s d) {n : Usize} (run : scope.Scopes.fresh s = .ok n)
    (small : n.val < Usize.max) : total s s.order.val ≤ n.val := by
  have loop : ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (t : Usize), Rest it xs →
      (∀ i ∈ xs, i.val < g.bodies.val.length) → ∀ n, scope.Scopes.fresh_loop it s.levels s.order
        s.earlier s.start s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded
        s.indexed s.module_reads t = .ok n → n.val < Usize.max → t.val + total s xs ≤ n.val := by
    intro xs
    induction xs with
    | nil =>
      intro it t pending _ n run _
      rw [scope.Scopes.fresh_loop.eq_def,exhausted pending,bind_ok] at run
      cases Result.ok_injective run
      simp [total]
    | cons x xs ih =>
      intro it t pending inside n run small
      obtain ⟨next,get,later⟩ := RustM2.more pending
      obtain ⟨l,level,read,_⟩ := finishes (level_runs q (inside x List.mem_cons_self))
      rw [scope.Scopes.fresh_loop.eq_def,get,bind_ok] at run
      simp only [uncurry_apply_pair] at run
      obtain ⟨l',known,run⟩ := returned run
      cases Result.ok_injective (known.symm.trans level)
      obtain ⟨u,add,run⟩ := returned run
      cases Result.ok_injective add
      have rest := ih next _ later (fun i hit => inside i (List.mem_cons_of_mem _ hit)) n run small
      rw [Structural.saturated,alloc.vec.Vec.len_val] at rest
      have here : span s x = l.occurrences.val.length := by simp only [span,read]
      simp only [alloc.vec.Vec.length] at rest
      simp only [total,List.map_cons,List.sum_cons,here] at rest ⊢
      omega
  rw [scope.Scopes.fresh] at run
  obtain ⟨it,iter,pending⟩ := finishes (iter_runs s.order)
  obtain ⟨it',same,run⟩ := returned run
  cases Result.ok_injective (iter.symm.trans same)
  have := loop s.order.val it _ pending q.listed n run small
  omega

/-- Exclude every undecided name of one body. -/
private theorem refused_runs (go : Iter graph.Name → scope.Scopes → graph.Instance →
      Result scope.Scopes)
    (step : ∀ it s i, go it s i = (do
      let (o,next) ← core.slice.iter.IteratorSliceIter.next it
      match o with
      | none => Result.ok s
      | some key => do
        let (_,t) ← scope.Scopes.exclude s i key
        go next t i)) :
    ∀ (xs : List graph.Name) (it : Iter graph.Name) (s : scope.Scopes) (n : Nat), Rest it xs →
      Noted b s n → b.excluded.entries.val.length + n + xs.length ≤ Usize.max →
      go it s i ⦃ u => Noted b u (n + xs.length) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it s n pending h _
    rw [step,exhausted pending,bind_ok]
    exact returns rfl h
  | cons x xs ih =>
    intro it s n pending h room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    simp only [List.length_cons] at room ⊢
    have size := h.refused
    have other := h.chosen
    obtain ⟨fresh,t,put,good,_,grown⟩ := Ownership.insert h.excluded i x () (by omega)
    have count : t.entries.val.length ≤ s.excluded.entries.val.length + 1 := by
      cases fresh with
      | false =>
        simp only [Bool.false_eq_true,↓reduceIte] at grown
        rw [grown]
        omega
      | true =>
        simp only [↓reduceIte] at grown
        simp only [grown.1,List.length_append,List.length_singleton]
        exact le_rfl
    rw [step,get,bind_ok]
    simp only [uncurry_apply_pair,scope.Scopes.exclude,put,bind_ok]
    rw [show n + (xs.length+1) = n + 1 + xs.length by omega]
    refine ih next _ (n+1) later ⟨?_,h.inferred,good,by dsimp only; omega,by dsimp only; omega⟩
      (by omega)
    conv_lhs => rw [h.same]

/-- Promote every chosen input of one body. -/
private theorem chosen_runs (held : Held g f) (inside : i.val < g.bodies.val.length)
    (brief : Still.Brief b f) (h : Noted b s n)
    (room : b.inferred.entries.val.length + n + span b i ≤ Usize.max) :
    «structure».inputs.Facts.publish_inputs f g s i ⦃ u => Noted b u (n + span b i) ⦄ := by
  have size := h.chosen
  have other := h.refused
  unfold «structure».inputs.Facts.publish_inputs
  step with summary_runs held inside as ⟨y,read,sums⟩
  have few := (brief i y read).1
  step with iter_runs as ⟨it,rest⟩
  obtain ⟨u,run,t,eq,good,grown⟩ := finishes (publish_loop (g := g) (i := i) _ it s rest
    sums.inputs h.inferred (by omega))
  refine returns run ?_
  subst eq
  refine ⟨?_,good,h.excluded,by dsimp only; omega,by dsimp only; omega⟩
  conv_lhs => rw [h.same]

/-- The names of all bodies without a final answer fit into the two tables. -/
private theorem noted_loop (q : Ground g b d) (held : Held g f) (brief : Still.Brief b f) :
    ∀ (r : Nat) (s : scope.Scopes) (c : Bool) (i : Usize) (n : Nat),
      b.order.val.length ≤ i.val + r → Noted b s n →
      b.inferred.entries.val.length + n + 2*total b (b.order.val.drop i.val) ≤ Usize.max →
      b.excluded.entries.val.length + n + 2*total b (b.order.val.drop i.val) ≤ Usize.max →
      finish_loop0 g s f c i ⦃ fun o => ∃ u e k, Noted b u k ∧
        k ≤ n + 2*total b (b.order.val.drop i.val) ∧ o = (u.levels,u.order,u.earlier,
          u.start,u.regions,u.unused,u.sites,u.properties,u.captures,u.inferred,u.excluded,
          u.indexed,u.module_reads,e) ⦄ := by
  intro r
  induction r with
  | zero =>
    intro s c i n done h _ _
    have order : s.order = b.order := by rw [h.same]
    rw [finish_loop0.eq_def]
    simp only [fetch,deref_val,bind_ok]
    rw [order,List.getElem?_eq_none (by omega)]
    exact returns rfl ⟨s,c,n,h,Nat.le_add_right ..,by rw [← order]⟩
  | succ r ih =>
    intro s c i n size h one two
    have order : s.order = b.order := by rw [h.same]
    rw [finish_loop0.eq_def]
    simp only [fetch,deref_val,bind_ok]
    rw [order]
    cases get : b.order.val[i.val]? with
    | none => exact returns rfl ⟨s,c,n,h,Nat.le_add_right ..,by rw [← order]⟩
    | some a =>
      obtain ⟨wide,here⟩ := List.getElem?_eq_some_iff.mp get
      have small : b.order.val.length ≤ Usize.max := b.order.property
      rw [List.drop_eq_getElem_cons wide,here] at one two
      rw [List.drop_eq_getElem_cons wide,here]
      simp only [total,List.map_cons,List.sum_cons] at one two ⊢
      have inside := q.listed a (List.mem_of_getElem? get)
      have ground := q.noted h
      step with SourceScheduledSettlement.add_runs as ⟨j,next⟩
      have next : j.val = i.val + 1 := by
        rw [next,Structural.saturated,show (1#usize : Usize).val = 1 from rfl]
        omega
      step with summary_runs held inside as ⟨y,read,sums⟩
      have few := brief a y read
      have go : ∀ t e k, Noted b t k → k ≤ n + 2*span b a → finish_loop0 g t f e j ⦃ fun o =>
          ∃ u e k, Noted b u k ∧
            k ≤ n + 2*(span b a + (List.map (span b) (b.order.val.drop (i.val+1))).sum) ∧
              o = (u.levels,u.order,u.earlier,u.start,u.regions,u.unused,u.sites,u.properties,
                u.captures,u.inferred,u.excluded,u.indexed,u.module_reads,e) ⦄ := by
        intro t e k more le
        obtain ⟨o,run,u,e,k',noted,less,eq⟩ := finishes (ih t e j k (by omega) more
          (by rw [next]; unfold total; omega) (by rw [next]; unfold total; omega))
        rw [next] at less
        unfold total at less
        exact returns run ⟨u,e,k',noted,by omega,eq⟩
      split
      · exact go s c n h (by omega)
      step with level_runs ground inside as ⟨l,_,_⟩
      split
      · refine via (fun _ : Bool => True) ?_ (fun e _ => ?_)
        · unfold scope.deferred.Scopes.examined
          step with level_runs ground inside as ⟨l'⟩
          split <;> ends trivial
        split
        · step with iter_runs as ⟨it,rest⟩
          refine via _ (refused_runs finish_loop0_loop0
            (fun it s i => finish_loop0_loop0.eq_def it s i) _ it s n rest h (by omega))
            (fun t noted => ?_)
          refine via _ (chosen_runs held inside brief noted (by omega)) (fun t noted => ?_)
          exact go t c _ noted (by omega)
        · refine via _ (chosen_runs held inside brief h (by omega)) (fun t noted => ?_)
          exact go t false _ noted (by omega)
      · step with iter_runs as ⟨it,rest⟩
        refine via _ (refused_runs finish_loop0_loop1
          (fun it s i => finish_loop0_loop1.eq_def it s i) _ it s n rest h (by omega))
          (fun t noted => ?_)
        refine via _ (chosen_runs held inside brief noted (by omega)) (fun t noted => ?_)
        exact go t c _ noted (by omega)

/-- The open targets of one body in the last projection. -/
private theorem last_targets (q : Ground g s d) {past : Nat × Nat} {cap top : Nat} :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (f : «structure».Facts) (c : Changes),
      Rest it xs → (∀ n ∈ xs, Written g n) → Kept g past cap top (k + xs.length) f c →
      project_final_loop0_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f c
        ⦃ u e => Kept g past cap top k u e ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it f c pending _ kept
    rw [project_final_loop0_loop0.eq_def,exhausted pending,bind_ok]
    exact returns rfl (by simpa using kept)
  | cons x xs ih =>
    intro it f c pending written kept
    obtain ⟨next,get,later⟩ := RustM2.more pending
    simp only [List.length_cons] at kept
    obtain ⟨⟨o,u,e⟩,run,_,held⟩ := finishes (target_runs (k := k + xs.length) q
      (h := ⟨kept.1,kept.2.weaken (by omega)⟩) (written x List.mem_cons_self))
    rw [project_final_loop0_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    change WP.spec (Aeneas.Std.bind («structure».opens.Facts.target f g s x c) _) _
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    exact ih next u e later (fun y hit => written y (List.mem_cons_of_mem _ hit)) held

/-- The last projection pays for every ordered body before it visits it. -/
private theorem final_loop (q : Ground g s 302) (few : ∀ i ∈ s.order.val, span s i ≤ 4194304)
    (rows : ∀ i ∈ s.order.val, targets g i ≤ span s i + 1) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (f : «structure».Facts)
      (m : budget.Meter), Rest it xs → (∀ i ∈ xs, i ∈ s.order.val) → Layered g m f →
      m.max_storage.val ≤ 16777216 → m.storage.val ≤ m.max_storage.val →
      project_final_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f m
        ⦃ u _t => Held g u ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it f m pending _ layer _ _
    rw [project_final_loop0.eq_def,exhausted pending,bind_ok]
    exact returns rfl layer.held
  | cons i xs ih =>
    intro it f m pending inside layer limit stored
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have listed := inside i List.mem_cons_self
    have low := q.listed i listed
    have size := few i listed
    have opened := rows i listed
    have answers := layer.answers
    have offered := layer.offered
    have wide : 4294967295 ≤ Usize.max := by scalar_tac
    obtain ⟨l,level,_,_⟩ := finishes (level_runs q low)
    rw [project_final_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    change WP.spec (Aeneas.Std.bind (scope.Scopes.level s i) _) _
    rw [level,bind_ok]
    step with SourceScheduledSettlement.add_runs as ⟨cost,_⟩
    obtain ⟨⟨paid,m1⟩,pay,_,_,_⟩ := finishes (spend_runs m cost)
    rw [pay,bind_ok]
    simp only [uncurry_apply_pair]
    cases paid with
    | false => exact returns rfl layer.held
    | true =>
      obtain ⟨_,_,storage,top,work,_⟩ := spent pay
      simp only [↓reduceIte]
      refine via (fun _ : Usize => True) ?_ (fun left _ => ?_)
      · unfold budget.Meter.unread
        dsimp only
        split <;> ends trivial
      have new : Changes.new left =
        .ok ⟨false,alloc.vec.Vec.new _,0#usize,left,alloc.vec.Vec.new _,0#usize⟩ := rfl
      rw [new,bind_ok]
      have start : Kept g (f.offers.answers.entries.val.length,0) 4227858447 (m.work.val/3)
          (targets g i + span s i*(302+2)) f
          ⟨false,alloc.vec.Vec.new _,0#usize,left,alloc.vec.Vec.new _,0#usize⟩ :=
        ⟨layer.held,⟨by simp; omega,by simp,by simp; omega,by simp; omega,by simp,by omega,
          by simp,by simp⟩⟩
      obtain ⟨⟨u,e⟩,run,kept⟩ := finishes (project_runs q low start)
      change WP.spec (Aeneas.Std.bind («structure».queries.Facts.project f g s i _) _) _
      rw [run,bind_ok]
      simp only [uncurry_apply_pair]
      step with body_runs q low as ⟨a,body,_⟩
      obtain ⟨v,row,written⟩ := q.opens i listed a body
      have items : graph.Graph.bundle_items g a.opens = .ok (alloc.vec.Vec.deref v) := by
        simp [graph.Graph.bundle_items,fetch,deref_val,row]
      have begins : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
          (alloc.vec.Vec.deref v) = .ok ⟨alloc.vec.Vec.deref v,0⟩ := rfl
      have pending : Rest ⟨alloc.vec.Vec.deref v,0⟩ v.val := by
        simpa only [deref_val] using rest_start (alloc.vec.Vec.deref v)
      have count : targets g i = v.val.length := by simp [targets,body,row]
      obtain ⟨⟨w,c⟩,run,kept⟩ := finishes (last_targets q (k := 0) v.val _ u e pending written
        (by rw [← count]; simpa using kept))
      rw [items,bind_ok,begins,bind_ok,run,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨y,t,settle,_,_⟩ := SourceScheduledProcess.settle c m1
      rw [settle,bind_ok]
      simp only [uncurry_apply_pair]
      cases y with
      | false => exact returns rfl kept.1
      | true =>
        obtain ⟨_,cap,same,sum,fits⟩ := settled settle (by rw [top]; exact limit)
          (by rw [storage,top]; exact stored)
        have more := kept.2.account
        have open_ := kept.2.offered
        rw [storage] at sum
        simp only [↓reduceIte]
        refine ih next w t later (fun j hit => inside j (List.mem_cons_of_mem _ hit))
          ⟨kept.1,?_,?_⟩ (by rw [cap,top]; exact limit) fits
        · dsimp only at more
          omega
        · rw [same]
          omega

/-- A calm change record beside any facts. -/
private theorem idle (h : Held g f) : Kept g (f.offers.answers.entries.val.length,0) 0
    f.offers.provided.entries.val.length 0 f
    ⟨false,alloc.vec.Vec.new _,0#usize,0#usize,alloc.vec.Vec.new _,0#usize⟩ :=
  ⟨h,⟨by simp,by simp,by simp,by simp,by simp,le_rfl,
    by simp,by simp⟩⟩

/-- Bodies of open regions recover the endpoints of their opened rows. -/
private theorem recover_loop (q : Ground g s d) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (f : «structure».Facts), Rest it xs →
      (∀ i ∈ xs, i.val < g.bodies.val.length) → Held g f →
      «structure».deferred.Facts.recover_opened_loop it f g s.levels s.order s.earlier s.start
        s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
        s.module_reads ⦃ u => Held g u ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it f pending _ h
    rw [«structure».deferred.Facts.recover_opened_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl h
  | cons i xs ih =>
    intro it f pending inside h
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have low := inside i List.mem_cons_self
    have go := fun u held => ih next u later (fun j hit => inside j (List.mem_cons_of_mem _ hit)) held
    obtain ⟨l,level,_,_⟩ := finishes (level_runs q low)
    rw [«structure».deferred.Facts.recover_opened_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    change WP.spec (Aeneas.Std.bind (scope.Scopes.level s i) _) _
    rw [level,bind_ok]
    split
    · exact go f h
    step with summary_runs h low as ⟨y,_,sums⟩
    split
    · exact go f h
    split
    case isFalse => exact go f h
    refine via (fun _ : Bool => True) ?_ (fun flag _ => ?_)
    · cases y.link <;> ends trivial
    split
    case isFalse => exact go f h
    cases row : y.row with
    | none => exact go f h
    | some n =>
      dsimp only
      have written := sums.row n row
      step with reference_runs h written as ⟨r,_,refs⟩
      have known := refs.resolution
      cases found : r.resolution <;> simp only [found,Selected] at known <;> try exact go f h
      dsimp only
      split
      · exact go f h
      step with property_runs q known as ⟨p,body⟩
      step with summary_runs h body as ⟨y1,_,sums1⟩
      refine via (fun e : «structure».Endpoint × Bool => Ended g e.1) ?_ ?_
      · have ends_ := sums1.endpoint
        cases eq : y1.endpoint <;> rw [eq] at ends_ <;> ends ends_
      rintro ⟨e,flag⟩ ended
      simp only [uncurry_apply_pair]
      split
      case isFalse => exact go f h
      step with edit_runs h low as ⟨x,back,_,good,put⟩
      obtain ⟨one,_⟩ := put {x with link := .Target p.body} {good with link := body}
      refine via _ (endpoint_runs q (idle one) low written ended) (fun u kept => ?_)
      exact go u kept.1

/-- The state that the solver leaves to the passes after it. Only the tables of
noted names differ from the scopes at the end of the loop, with at most `n`
further names in each, and no summary keeps more names than its level has
reads. -/
structure Left (g : graph.Graph) (b : scope.Scopes) (n : Nat) (u : scope.Scopes)
    (f : «structure».Facts) : Prop where
  noted : Noted b u n
  few : n ≤ 2*total b b.order.val
  ground : Ground g u 302
  held : Held g f
  brief : Still.Brief b f

/-- The end of the solver returns from the state of its loop. -/
theorem finish_runs (q : Ground g b 302) (layer : Layered g m f) (brief : Still.Brief b f)
    (limit : m.max_storage.val ≤ 16777216) (stored : m.storage.val ≤ m.max_storage.val)
    (few : ∀ i ∈ b.order.val, span b i ≤ 4194304)
    (rows : ∀ i ∈ b.order.val, targets g i ≤ span b i + 1)
    (one : b.inferred.entries.val.length + 2*total b b.order.val ≤ Usize.max)
    (two : b.excluded.entries.val.length + 2*total b b.order.val ≤ Usize.max) :
    ∃ u v t n, finish g b f m = .ok (u,v,t) ∧ Left g b n u v := by
  obtain ⟨_,run,u,e,k,noted,small,rfl⟩ := finishes (noted_loop q layer.held brief _ b true 0#usize 0
    (Nat.le_add_left ..) (.start q 0) (by simpa using one) (by simpa using two))
  have ground := q.noted noted
  have order : u.order = b.order := by rw [noted.same]
  have cells : ∀ i, span u i = span b i := fun i => by rw [noted.same]; rfl
  obtain ⟨it,iter,pending⟩ := finishes (iter_runs u.order)
  obtain ⟨⟨v,t⟩,last,held⟩ := finishes (final_loop ground
    (fun i hit => by rw [cells]; exact few i (by rwa [← order]))
    (fun i hit => by rw [cells]; exact rows i (by rwa [← order])) _ it f m pending
    (fun _ hit => hit) layer limit stored)
  have project : project_final g u f m = .ok (v,t) := by
    unfold project_final
    dsimp only
    rw [iter,bind_ok]
    exact last
  obtain ⟨w,back,sound⟩ := finishes (recover_loop ground _ it v pending ground.listed held)
  have recover : «structure».deferred.Facts.recover_opened v g u = .ok w := by
    unfold «structure».deferred.Facts.recover_opened
    dsimp only
    rw [iter,bind_ok]
    exact back
  have settled : ∀ {x : «structure».Facts} (e : Bool), Held g x → Held g {x with settled := e} :=
    fun e h => {h with}
  have goal : finish g b f m ⦃ fun r => r.1 = u ∧ Held g r.2.1 ⦄ := by
    unfold finish
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    change WP.spec (Aeneas.Std.bind (project_final g u f m) _) _
    rw [project,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · ends ⟨rfl,held⟩
    split
    · refine via (fun _ : Bool => True) (returns rfl trivial) (fun flag _ => ?_)
      split
      · ends ⟨rfl,settled _ held⟩
      · change WP.spec (Aeneas.Std.bind («structure».deferred.Facts.recover_opened v g u) _) _
        rw [recover,bind_ok]
        ends ⟨rfl,settled _ sound⟩
    · ends ⟨rfl,settled _ held⟩
  obtain ⟨⟨u',v',t'⟩,run,same,held⟩ := finishes goal
  dsimp only at same held
  rw [same] at run
  exact ⟨u,v',t',k,run,noted,by simpa using small,ground,held,
    (Still.finished ⟨rfl,brief⟩ run).2⟩

end RustM4.Configured.SourceReachedSettlement
