import Proofs.M4.SourceSettlingFresh

/-! The tables of open providers and of kept answers stay small. Each pass of
the solver pays for what it adds to them, so a clean meter bounds both tables.
The last projection pays in the same way, and the passes after it add nothing. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open SourceScheduledSettlement SourceReachedSettlement SourceScheduledResolution
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Lookup.Census (References)

variable {g : graph.Graph} {b s u : scope.Scopes} {d k : Nat} {f t : «structure».Facts}
  {m : budget.Meter} {o : «structure».Facts}

/-- Both tables of offers leave room. -/
def Slim (f : «structure».Facts) : Prop :=
  f.offers.answers.entries.val.length + 304 ≤ Usize.max ∧
    f.offers.provided.entries.val.length < Usize.max

private theorem slim_layer (layer : Layered g m f) (limit : m.max_storage.val ≤ 16777216)
    (stored : m.storage.val ≤ m.max_storage.val) : Slim f := by
  have large : 4294967295 ≤ Usize.max := by scalar_tac
  have one := layer.answers
  have two := layer.offered
  have top : m.work.val ≤ Usize.max := by scalar_tac
  constructor <;> omega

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

/-- The last projection pays for its answers and for its open providers. -/
private theorem final_loop (q : Ground g s 302) (few : ∀ i ∈ s.order.val, span s i ≤ 4194304)
    (rows : ∀ i ∈ s.order.val, targets g i ≤ span s i + 1) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (f : «structure».Facts)
      (m : budget.Meter), Rest it xs → (∀ i ∈ xs, i ∈ s.order.val) → Layered g m f →
      m.max_storage.val ≤ 16777216 → m.storage.val ≤ m.max_storage.val →
      project_final_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f m
        ⦃ u t => Held g u ∧ (t.failure = none → Slim u) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it f m pending _ layer limit stored
    rw [project_final_loop0.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨layer.held,fun _ => slim_layer layer limit stored⟩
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
    obtain ⟨⟨paid,m1⟩,pay,_,_,_⟩ := finishes
        (RustM4.Configured.SourceReachedSettlement.Agreed.spend_runs m cost)
    rw [pay,bind_ok]
    simp only [uncurry_apply_pair]
    cases paid with
    | false => exact returns rfl ⟨layer.held,fun _ => slim_layer layer limit stored⟩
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
      have count : targets g i = v.val.length := by
        simp [SourceScheduledSettlement.targets,body,row]
      obtain ⟨⟨w,c⟩,run,kept⟩ := finishes (last_targets q (k := 0) v.val _ u e pending written
        (by rw [← count]; simpa using kept))
      rw [items,bind_ok,begins,bind_ok,run,bind_ok]
      simp only [uncurry_apply_pair]
      obtain ⟨y,t,settle,_,refused⟩ := SourceScheduledProcess.settle c m1
      rw [settle,bind_ok]
      simp only [uncurry_apply_pair]
      cases y with
      | false => exact returns rfl ⟨kept.1,fun clean => absurd clean (refused rfl)⟩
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

/-- Recovered endpoints add nothing to the offers. -/
private theorem recover_loop (q : Ground g s d) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (f : «structure».Facts), Rest it xs →
      (∀ i ∈ xs, i.val < g.bodies.val.length) → Held g f ∧ Slim f →
      «structure».deferred.Facts.recover_opened_loop it f g s.levels s.order s.earlier s.start
        s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
        s.module_reads ⦃ u => Held g u ∧ Slim u ⦄ := by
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
    have go := fun u held => ih next u later (fun j hit => inside j (List.mem_cons_of_mem _ hit))
        held
    obtain ⟨l,level,_,_⟩ := finishes (level_runs q low)
    rw [«structure».deferred.Facts.recover_opened_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    change WP.spec (Aeneas.Std.bind (scope.Scopes.level s i) _) _
    rw [level,bind_ok]
    split
    · exact go f h
    step with summary_runs h.1 low as ⟨y,_,sums⟩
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
      step with reference_runs h.1 written as ⟨r,_,refs⟩
      have known := refs.resolution
      cases found : r.resolution <;> simp only [found,Selected] at known <;> try exact go f h
      dsimp only
      split
      · exact go f h
      step with property_runs q known as ⟨p,body⟩
      step with summary_runs h.1 body as ⟨y1,_,sums1⟩
      refine via (fun e : «structure».Endpoint × Bool => Ended g e.1) ?_ ?_
      · have ends_ := sums1.endpoint
        cases eq : y1.endpoint <;> rw [eq] at ends_ <;> ends ends_
      rintro ⟨e,flag⟩ ended
      simp only [uncurry_apply_pair]
      split
      case isFalse => exact go f h
      step with edit_runs h.1 low as ⟨x,back,_,good,put⟩
      obtain ⟨one,same⟩ := put {x with link := .Target p.body} {good with link := body}
      refine via _ (endpoint_runs q (idle one) low written ended) (fun u kept => ?_)
      have first := kept.2.account
      have second := kept.2.offered
      rw [same] at first second
      obtain ⟨left,right⟩ := h.2
      refine go u ⟨kept.1,?_,?_⟩
      · simp at first
        omega
      · omega

/-- The end of the solver leaves small tables. -/
theorem finish_slim {v : «structure».Facts} {t : budget.Meter}
    (run : solve.finish g b f m = .ok (u,v,t)) (clean : t.failure = none) (q : Ground g u 302)
    (layer : Layered g m f) (limit : m.max_storage.val ≤ 16777216)
    (stored : m.storage.val ≤ m.max_storage.val)
    (few : ∀ i ∈ u.order.val, span u i ≤ 4194304)
    (rows : ∀ i ∈ u.order.val, targets g i ≤ span u i + 1) : Slim v := by
  have last : ∀ {f1 m1}, project_final g u f m = .ok (f1,m1) → Held g f1 ∧
      (m1.failure = none → Slim f1) := by
    intro f1 m1 call
    obtain ⟨it,iter,pending⟩ := finishes (iter_runs u.order)
    obtain ⟨⟨_,_⟩,again,held⟩ := finishes (final_loop q few rows _ it f m pending
      (fun _ hit => hit) layer limit stored)
    unfold project_final at call
    dsimp only at call
    rw [iter,bind_ok,again] at call
    cases Result.ok_injective call
    exact held
  have back : ∀ {f1 f2}, «structure».deferred.Facts.recover_opened f1 g u = .ok f2 → Held g f1 →
      Slim f1 → Slim f2 := by
    intro f1 f2 call held slim
    obtain ⟨it,iter,pending⟩ := finishes (iter_runs u.order)
    obtain ⟨_,again,_,ok⟩ := finishes (recover_loop q _ it f1 pending q.listed ⟨held,slim⟩)
    unfold «structure».deferred.Facts.recover_opened at call
    dsimp only at call
    rw [iter,bind_ok,again] at call
    cases Result.ok_injective call
    exact ok
  unfold solve.finish at run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,complete⟩,_,run⟩ := returned run
  obtain ⟨⟨f1,m1⟩,project,run⟩ := returned run
  simp only [uncurry_apply_pair] at run project
  split at run
  · next failed =>
    cases Result.ok_injective run
    simp [clean] at failed
  next calm =>
  have quiet : m1.failure = none := by simpa using calm
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact (last project).2 quiet
    · obtain ⟨f2,recover,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨held,slim⟩ := last project
      have ok : Slim f2 := back recover held (slim quiet)
      exact ok
  · cases Result.ok_injective run
    exact (last project).2 quiet

/-- The pass that orders the inputs changes no offers, no built-in definition and no miss. -/
private def Stay (g : graph.Graph) (o f : «structure».Facts) : Prop :=
  f.offers = o.offers ∧ f.prelude = o.prelude ∧ (Traced g o → Traced g f)

private theorem Stay.edit {i : graph.Instance} {x back} (h : Stay g o f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary)
    (same : v.direct_miss = x.direct_miss := by exact rfl) : Stay g o (back v) := by
  have all := fun q => (h.2.2 q).edit run v same
  rw [(SourceScheduledRewriting.edited_at run).2] at all ⊢
  exact ⟨h.1,h.2.1,all⟩

private theorem Stay.refer {i x back} (h : Stay g o f) (run : Facts.at f i = .ok (x,back))
    (v : Reference) : Stay g o (back v) := by
  have all := fun q => (h.2.2 q).refer run v
  have step := References.write (show References f f from rfl) run v
  rw [show back v = _ from step] at all ⊢
  exact ⟨h.1,h.2.1,all⟩

private theorem lowers (g : graph.Graph) (s : scope.Scopes) :
    ∀ it x, Stay g o x → Returns (Stay g o) («structure».order.Facts.order_loop it x g s) := by
  apply «structure».order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Stay g o x → Returns (Stay g o) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih j x h _ run
    | some _ =>
      obtain ⟨⟨_,_⟩,at_,run⟩ := returned run
      exact ih j _ (h.refer at_ _) _ run

private theorem arranged {i} (h : Stay g o f)
    (run : «structure».order.Facts.order f g s i = .ok t) : Stay g o t := by
  unfold «structure».order.Facts.order at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,loop,run⟩ := returned run
  have h := lowers g s _ _ h _ loop
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,write,run⟩ := returned run
  have h := h.edit write {y with detected := v}
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · unfold «structure».inputs.Facts.reorder_inputs at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨y,_⟩,keep,run⟩ := returned run
    have same : Stay g o y := by
      split at keep
      · obtain ⟨_,_,keep⟩ := returned keep
        cases Result.ok_injective keep
        exact h
      cases Result.ok_injective keep
      exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨y,_⟩,last,run⟩ := returned run
    cases Result.ok_injective run
    exact same.edit last _
  cases Result.ok_injective run
  exact h

private theorem marks_inner (g : graph.Graph) : ∀ it x, Stay g o x →
    Returns (Stay g o) («structure».order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply «structure».order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Stay g o x → Returns (Stay g o) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih j {x with spreads := true} h _ run
    exact ih j x h _ run

private theorem marks_outer (g : graph.Graph) : ∀ it x, Stay g o x →
    Returns (Stay g o) («structure».order.Facts.order_inputs_loop0 it x g) := by
  apply «structure».order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Stay g o x → Returns (Stay g o) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,inner,run⟩ := returned run
    exact ih j _ (marks_inner g _ _ h _ inner) _ run

private theorem sorted_bodies (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Stay g o x → Returns (Stay g o) («structure».order.Facts.order_inputs_loop1 it x g
      v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply «structure».order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4
    i5 v5 v6 (motive := fun loop => ∀ it x, Stay g o x → Returns (Stay g o) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,one,run⟩ := returned run
    exact ih j _ (arranged h one) _ run

/-- Ordered inputs leave the offers, the built-in definitions and the misses alone. -/
theorem ordered_offers (run : «structure».order.Facts.order_inputs f g s = .ok (t,u)) :
    t.offers = f.offers ∧ t.prelude = f.prelude ∧ (Traced g f → Traced g t) := by
  unfold «structure».order.Facts.order_inputs at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,two,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  have first : Stay g f f := ⟨rfl,rfl,id⟩
  exact sorted_bodies g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (marks_outer g _ _ first _ one) _ two

end RustM4.Configured.SourceSettling
